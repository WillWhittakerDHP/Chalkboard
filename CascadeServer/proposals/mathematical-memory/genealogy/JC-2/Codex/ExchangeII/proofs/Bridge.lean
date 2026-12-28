import Base
namespace Bridge
variable {X O Y E : Type} (s : X → Prop) (p : X → O → Prop) (q : X → Y)
def field (a : Y) (c : O) := ∃ x, s x ∧ q x = a ∧ p x c
theorem fieldLaw : (∀ c a b, field s p q a c → field s p q b c → a = b) ↔ Trial.rel s p q := by
  constructor
  · intro h x hx y hy c h1 h2
    exact h c _ _ ⟨x,hx,rfl,h1⟩ ⟨y,hy,rfl,h2⟩
  · rintro h c a b ⟨x,hx,rfl,u⟩ ⟨y,hy,rfl,v⟩
    exact h x hx y hy c u v
theorem futureReports (d : E → X → X) (r : X → Y → Prop) :
    (∀ c, Trial.lasts d (Trial.common r) (fun x => s x ∧ p x c)) ↔
    ∃ f : O → List E → Y, ∀ x, s x → ∀ c, p x c → ∀ w, r (Trial.walk d w x) (f c w) := by
  constructor
  · intro h
    exact ⟨fun c w => Classical.choose (h c w), fun x hx c pc w =>
      Classical.choose_spec (h c w) _ ⟨x,⟨hx,pc⟩,rfl⟩⟩
  · rintro ⟨f,h⟩ c w
    refine ⟨f c w,?_⟩
    rintro _ ⟨x,⟨a,b⟩,rfl⟩
    exact h x a c b w
end Bridge
