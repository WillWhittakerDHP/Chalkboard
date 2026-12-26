// A disposable consumer: the Scheduler's own settleFrequencies ($SCHEDULER, read only) and the package ($SHARED_WORK), on
// the Bench's workloads, each against the reference's answers on stdin. Nothing of the Scheduler is changed or called live.
import { registerHooks } from 'node:module'
import { existsSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { isDeepStrictEqual as same } from 'node:util'
registerHooks({ resolve(s, c, next) {
  if (s.startsWith('.') && s.endsWith('.js') && c.parentURL) {
    const ts = new URL(s.slice(0, -3) + '.ts', c.parentURL)
    if (existsSync(fileURLToPath(ts))) return next(ts.href, c)
  }
  return next(s, c)
} })
const at = (root, p) => import(pathToFileURL(`${process.env[root]}/${p}`).href)
const { settleFrequencies } = await at('SCHEDULER', 'shared/inspection/work/frequency.ts')
const { play } = await at('SHARED_WORK', 'serve.mjs')
const item = ([id, group, minutes, fee, first]) => ({ zeroOutWork: false, baseTime: minutes, baseFee: fee, feePerUnit: 0, overageFee: 0, timePerUnit: 0,
  targets: [], projections: [{ minutes, targets: [] }], use: { id, workId: group, timeFrequency: 'perAppointment', feeFrequency: 'perAppointment', ...(first ? { chargeId: id } : {}) } })
const outcome = items => {
  try {
    const s = settleFrequencies(items)
    return [s, { minutes: s.reduce((n, i) => n + i.projections.reduce((m, p) => m + p.minutes, 0), 0), fee: s.reduce((n, i) => n + i.baseFee, 0),
      owners: s.filter(i => i.use.chargeId === i.use.id).map(i => [i.use.workId, i.use.id]).sort() }]
  } catch (e) {
    if (e.constructor.name === 'WorkConfigurationError') return [items, null]
    if (e instanceof TypeError && items.some(i => !i.projections.length)) return [items, 'a use that reports nothing has no projection to settle again']
    throw e
  }
}
const run = (initial, ops, reuse) => {
  let items = initial.map(item), [settled, seen] = outcome(items)
  const out = [seen]
  for (const [op, ...a] of ops) {
    let from = reuse === 'fresh' ? items : settled
    // `retained`: the settled result, with each present use's own terms and priority put back beside it
    if (reuse === 'retained') from = settled.map(s => { const o = items.find(i => i.use.id === s.use.id); return { ...s, baseTime: o.baseTime, baseFee: o.baseFee, projections: o.projections, use: o.use } })
    items = items.filter(i => i.use.id !== a[0]); from = from.filter(i => i.use.id !== a[0])
    if (op === 'add') { items.push(item(a)); from = [...from, item(a)] }
    ;[settled, seen] = outcome(from); out.push(seen)
  }
  return out
}
let text = ''
for await (const c of process.stdin) text += c
const totals = v => v && { minutes: v.minutes, fee: v.fee }
const table = {}
const note = (who, w, got, want) => {
  const at = got.findIndex((g, i) => !same(g, want[i]))
  const t = table[who] ??= { agree: 0, checkpoints: 0, diverges: {} }
  t.checkpoints += want.length; t.agree += got.filter((g, i) => same(g, want[i])).length
  if (at >= 0) t.diverges[w] = `op${at}` + (typeof got[at] === 'string' ? ' (cannot be settled)' : '')
}
for (const [w, { initial, ops, expected, lawful }] of Object.entries(JSON.parse(text))) {
  for (const reuse of ['fresh', 'settled', 'retained']) note(`scheduler, ${reuse}`, w, run(initial, ops, reuse), expected)
  const pk = (kind, q) => play(kind, initial, ops, q).map(v => v.refused ? null : v)
  note('package members, settled', w, pk('members', 'settled'), expected)
  for (const k of ['counts', 'reported', 'composed-all']) note(`package ${k}, totals`, w, pk(k, 'totals'), expected.map(totals))
  if (lawful.exact) note('package counts, totals, where requests are exact', w, pk('counts', 'totals'), expected.map(totals))
  if (lawful.agreeing) note('package composed-changes, totals, where terms agree', w, pk('composed-changes', 'totals'), expected.map(totals))
}
console.log(JSON.stringify(table, null, 1))
