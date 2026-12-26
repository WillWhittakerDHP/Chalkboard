// One request on stdin, every checkpoint on stdout: how a process in another language uses the package.
import { members, counts, reported } from './shared.mjs'
import { composed } from './composed.mjs'
export const kinds = { members, counts, reported, 'composed-all': composed('all'), 'composed-changes': composed('changes') }
const use = ([id, group, minutes, fee, first]) => ({ id, group, minutes, fee, first })
export function play(kind, initial, ops, query) {
  const k = kinds[kind]
  let s = k.load(initial.map(use))
  const out = [k[query](s)]
  for (const [op, ...a] of ops) {
    s = op === 'add' ? k.add(s, use(a)) : k.remove(s, a[0], a[1])
    out.push(k[query](s))
  }
  return out
}
if (import.meta.url === `file://${process.argv[1]}`) {
  let text = ''
  for await (const c of process.stdin) text += c
  const { kind, initial, ops, query } = JSON.parse(text)
  process.stdout.write(JSON.stringify(play(kind, initial, ops, query)))
}
