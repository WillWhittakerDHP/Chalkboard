// Two parts behind one interface: `members` upstream decides whether a request changed anything, `counts` downstream gives
// the totals. With `forward: "all"` every request is passed on, with "changes" only those that changed the membership.
import { members, counts } from './shared.mjs'
export const composed = forward => ({
  load: uses => ({ up: members.load(uses), down: counts.load([...members.load(uses).values()]) }),
  add: (s, u) => {
    const had = s.up.get(u.id)
    if (forward === 'changes' && had) s.down = counts.remove(s.down, had.id, had.group)
    s.up = members.add(s.up, u); s.down = counts.add(s.down, u)
    return s
  },
  remove: (s, id, group) => {
    const had = s.up.get(id)
    s.up = members.remove(s.up, id)
    if (forward === 'all' || had) s.down = counts.remove(s.down, id, had?.group ?? group)
    return s
  },
  totals: s => counts.totals(s.down),
})
