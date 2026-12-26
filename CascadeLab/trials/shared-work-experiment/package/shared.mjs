// What several uses of one shared piece of work come to: the work is done once and charged once, and one use reports each.
// A use: {id, group, minutes, fee, first}. `first` is 1 where the use already carries a charge, and such a use reports the
// fee before any other; otherwise the smallest id does. Three ways to keep it while uses come and go.
const order = (a, b) => b.first - a.first || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0)
const settled = uses => {
  const groups = new Map()
  for (const u of [...uses].sort(order)) {
    const g = groups.get(u.group)
    if (!g) groups.set(u.group, u)
    else if (g.minutes !== u.minutes || g.fee !== u.fee) return { refused: u.group }
  }
  const owners = [...groups].map(([group, u]) => [group, u.id]).sort()
  let minutes = 0, fee = 0
  for (const u of groups.values()) { minutes += u.minutes; fee += u.fee }
  return { minutes, fee, owners }
}

// every use, with the terms and priority it came with
export const members = {
  load: uses => new Map(uses.map(u => [u.id, u])),
  add: (s, u) => s.set(u.id, u),
  remove: (s, id) => (s.delete(id), s),
  settled: s => settled(s.values()),
  totals: s => { const r = settled(s.values()); return r.refused ? r : { minutes: r.minutes, fee: r.fee } },
}

// how many uses each group has, and the group's terms
export const counts = {
  load: uses => uses.reduce(counts.add, { groups: new Map(), of: new Map() }),
  add: (s, u) => {
    const g = s.groups.get(u.group)
    if (g) g.n += 1
    else s.groups.set(u.group, { n: 1, minutes: u.minutes, fee: u.fee })
    return s
  },
  remove: (s, id, group) => { const g = s.groups.get(group); if (g && (g.n -= 1) <= 0) s.groups.delete(group); return s },
  totals: s => { let minutes = 0, fee = 0; for (const g of s.groups.values()) { minutes += g.minutes; fee += g.fee } return { minutes, fee } },
}

// a list of uses as they were last settled: who does not report carries nothing. What a caller has when it feeds one
// settlement's result to the next.
export const reported = {
  load: uses => reported.again(uses.map(u => ({ ...u }))),
  again: uses => {
    const seen = new Set()
    return [...uses].sort(order).map(u => seen.has(u.group) ? { ...u, minutes: 0, fee: 0 } : (seen.add(u.group), u))
  },
  add: (s, u) => reported.again([...s, u]),
  remove: (s, id) => reported.again(s.filter(u => u.id !== id)),
  totals: s => { let minutes = 0, fee = 0; for (const u of s) { minutes += u.minutes; fee += u.fee } return { minutes, fee } },
}
