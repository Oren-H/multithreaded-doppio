import ConLecheX86.F2.Prove.Head.Rounds

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {W : KView} (hs : W.Stk)

/-- Two ranges that may be written, one behind the other. -/
theorem wrOK_two {a : BitVec 64} {n k : Nat} (h1 : WrOK a n) (h2 : WrOK (a + BitVec.ofNat 64 n) k) : WrOK a (n + k) := by
  intro j hj
  by_cases h : j < n
  · exact h1 j h
  · have h3 := h2 (j - n) (by omega)
    have e : ((a + BitVec.ofNat 64 n).toNat + (j - n)) % 2 ^ 64 = (a.toNat + j) % 2 ^ 64 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e] at h3; exact h3

omit [XHost] in
theorem at136 {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) : (b + 136#64).toNat = b.toNat + 136 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem at24880 {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) : (b + 24880#64).toNat = b.toNat + 24880 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The cells at the lower top.** -/
theorem room_cells {S B b : BitVec 64} {x : KImg (KView.withEnv W)} (hb : b.toNat + 24880 < 2 ^ 64) (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat) :
    (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ (b + 136#64)) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗
      memRegion (b + 24880#64) ((hs.stk x).lim.toNat - (b + 24880#64).toNat)) ∗ AreaB b =
      KCells (KView.withEnv W) S B (hs.setTop x (b + 136#64)) ∗ memRegion (b + 128#64) 8 := by
  have hl := (hs.stk x).lim.isLt
  have e : memRegion (b + 136#64) ((hs.stk x).lim.toNat - (b + 136#64).toNat) =
      memRegion (b + 136#64) 24744 ∗ memRegion (b + 24880#64) ((hs.stk x).lim.toNat - (b + 24880#64).toNat) := by
    have h1 := memRegion_split (b + 136#64) 24744 ((hs.stk x).lim.toNat - (b.toNat + 24880)) (by omega)
    rw [at136 hb, at24880 hb, show (hs.stk x).lim.toNat - (b.toNat + 136) = 24744 + ((hs.stk x).lim.toNat - (b.toNat + 24880)) by omega, h1, BitVec.add_assoc]
    rfl
  rw [hs.kcells_raised, e, areaB_back]
  ac_rfl

/-- **The state's word of the room**: given back. -/
theorem room_give {fe : EnvV} {b : BitVec 64} {x : KImg (KView.withEnv W)} {σ : RState} (hb : b.toNat + 24880 < 2 ^ 64) (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat)
    (htop : (hs.stk x).top = b + 24880#64) (h : KRep (KView.withEnv W) fe x σ) : KRep (KView.withEnv W) fe (hs.setTop x (b + 136#64)) (gvS σ) := by
  have h1 := hs.krep_setTop (b + 136#64) h
  have h2 := hs.krep_room h
  have e : gvS σ = { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - (b + 136#64).toNat } } := by
    unfold gvS
    rw [h2, backBytes_eq, htop, at136 hb, at24880 hb, show (hs.stk x).lim.toNat - (b.toNat + 24880) + 24744 = (hs.stk x).lim.toNat - (b.toNat + 136) by omega]
  rw [e]; exact h1

/-- **The state's word of the room**: taken again. -/
theorem room_take {fe : EnvV} {b : BitVec 64} {x : KImg (KView.withEnv W)} {σ : RState} (hb : b.toNat + 24880 < 2 ^ 64)
    (htop : (hs.stk x).top = b + 136#64) (h : KRep (KView.withEnv W) fe x σ) : KRep (KView.withEnv W) fe (hs.setTop x (b + 24880#64)) (tkS σ) := by
  have h1 := hs.krep_setTop (b + 24880#64) h
  have h2 := hs.krep_room h
  have e : tkS σ = { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - (b + 24880#64).toNat } } := by
    unfold tkS
    rw [h2, backBytes_eq, htop, at136 hb, at24880 hb, show (hs.stk x).lim.toNat - (b.toNat + 136) - 24744 = (hs.stk x).lim.toNat - (b.toNat + 24880) by omega]
  rw [e]; exact h1

/-- **What the image at the lower top may access.** -/
theorem room_acc {S B b : BitVec 64} {x : KImg (KView.withEnv W)} (hacc : AreaAcc b) (hlow : 266240 ≤ b.toNat) (h8 : b.toNat % 8 = 0)
    (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat) (htop : (hs.stk x).top = b + 24880#64) (h : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setTop x (b + 136#64)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, k2, -, -, k5⟩ := hs.acc h5
  have k2 : WrOK (hs.stk x).top ((hs.stk x).lim.toNat - (hs.stk x).top.toNat) := k2
  have hb := hacc.2
  refine ⟨h1, h2, h3, h4, hs.acc_set h5 ⟨?_, ?_, ?_, ?_, k5⟩⟩
  · show (b + 136#64).toNat ≤ (hs.stk x).lim.toNat
    rw [at136 hb]; omega
  · show WrOK (b + 136#64) ((hs.stk x).lim.toNat - (b + 136#64).toNat)
    rw [at136 hb, show (hs.stk x).lim.toNat - (b.toNat + 136) = 24744 + ((hs.stk x).lim.toNat - (b.toNat + 24880)) by omega]
    refine wrOK_two (hacc.1.sub 136 24744 (by decide)) ?_
    rw [htop, at24880 hb] at k2
    rw [BitVec.add_assoc]; exact k2
  · show ConLecheX86.Hand.Kept.FrXs.LOW ≤ (b + 136#64).toNat
    rw [at136 hb]; exact Nat.le_trans hlow (Nat.le_add_right _ _)
  · show (b + 136#64).toNat % 8 = 0
    rw [at136 hb]; omega

/-- **Behind a question.** `x'`: the image that the callee leaves; at the old top it is as a call from `x` leaves it, and `x'` is that image at the lower top. -/
theorem room_back {b : BitVec 64} {x x' : KImg (KView.withEnv W)} (htop : (hs.stk x).top = b + 24880#64)
    (h : KGeom (KView.withEnv W) (hs.setTop x (b + 136#64)) x') :
    KGeom (KView.withEnv W) x (hs.setTop x' (b + 24880#64)) ∧ (hs.stk x').top = b + 136#64 ∧ (hs.stk x').lim = (hs.stk x).lim ∧
      x' = hs.setTop (hs.setTop x' (b + 24880#64)) (b + 136#64) := by
  obtain ⟨h1, h2⟩ := hs.kgeom_setTop h
  rw [htop] at h1
  have h3 : (hs.stk x').top = b + 136#64 := by rw [h2]
  refine ⟨h1, h3, by rw [h2], ?_⟩
  rw [hs.setTop_setTop, ← h3, hs.setTop_self]

end ConLecheX86.F2.Prove.Head
