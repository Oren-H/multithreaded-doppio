import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The emptied table: every slot 0, the count 0, the geometry and limit of `t`. -/
def SideImg.zero (t : SideImg) : SideImg := { t with count := 0, slots := List.replicate t.slots.length 0 }

theorem SideImg.zero_slot (t : SideImg) (i : Nat) : t.zero.slot i = 0 := by
  simp [SideImg.zero, SideImg.slot, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem SideImg.zero_findAux (t : SideImg) (h : Nat) : ∀ fuel d, t.zero.findAux h fuel d = none
  | 0, _ => rfl
  | fuel + 1, d => by
    simp only [SideImg.findAux, SideImg.zero_slot, ite_true]

theorem SideImg.zero_get (t : SideImg) (h : Nat) : t.zero.get h = 0 := by
  simp only [SideImg.get, SideImg.find, SideImg.zero_findAux]

theorem SideImg.zero_occ (t : SideImg) : t.zero.occ = 0 := by
  simp [SideImg.occ, SideImg.zero_slot]

/-- **The emptied table is a view of every memo that holds no 12-byte node**: its safety part from `t`'s, the
machine's answer `0` for every handle, no slot occupied. -/
theorem SideView.zero {st : Store} {m : Handle → Option Handle} {t : SideImg} (hok : SideOK t)
    (hm : ∀ (h : Handle) (v : Node), st.node? h = some v → v.small = true → m h = none) :
    SideView st m t.zero where
  ok :=
    { lg_pos := hok.lg_pos
      lg_le := hok.lg_le
      len := by simp only [SideImg.zero, List.length_replicate]; exact hok.len
      count := by rw [SideImg.zero_occ]; rfl
      limit := Nat.zero_le _
      limit_lt := hok.limit_lt
      key_pos := fun i _ hs => absurd (SideImg.zero_slot t i) hs
      wrap := by simp only [SideImg.zero, List.length_replicate]; exact hok.wrap }
  small := fun i _ hs => absurd (SideImg.zero_slot t i) hs
  get := fun h v hv hs => Or.inl ⟨SideImg.zero_get t h, hm h v hv hs⟩
  uniq := fun i _ _ _ hs _ _ => absurd (SideImg.zero_slot t i) hs

end ConLecheX86.Prove.Store
