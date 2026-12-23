import ConLecheX86.Prove.F11.G4.Part144.CbcSlotAux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.CbcDs

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.P4
open ConLecheX86.Prove.F11.G4.Part144.Cbc
open ConLecheX86.Prove.F11.G4.Part144.Cbc.SlotAux (holds_left holds_right pure_of_holds holds_of_sat)

theorem pads_nil [XHost] (qs : List (BitVec 64)) (q q' : BitVec 64) :
    SlotAux.keyPads [] [] qs q q' = ⌜q = q'⌝ := rfl

theorem pads_cons [XHost] (w a n : BitVec 64) (kw : List (BitVec 64)) (k : ClassKey)
    (ks : List ClassKey) (q2 : BitVec 64) (qs : List (BitVec 64)) (q q' : BitVec 64) :
    SlotAux.keyPads (w :: a :: n :: kw) (k :: ks) (q2 :: qs) q q' =
      ⌜q.toNat ≤ a.toNat ∧ a.toNat + round8 (4 * k.ds.length) ≤ q2.toNat ∧
          ∀ d ∈ k.ds, d < 2 ^ 32⌝ ∗
        (memRegion q (a.toNat - q.toNat) ∗
          memRegion (a + BitVec.ofNat 64 (4 * k.ds.length)) (q2.toNat - a.toNat - 4 * k.ds.length) ∗
          SlotAux.keyPads kw ks qs q2 q') := rfl

theorem pads_short [XHost] (w a n : BitVec 64) (kw : List (BitVec 64)) (k : ClassKey)
    (ks : List ClassKey) (q q' : BitVec 64) :
    SlotAux.keyPads (w :: a :: n :: kw) (k :: ks) [] q q' = ⌜False⌝ := rfl

theorem segs_nil [XHost] (q q' : BitVec 64) : keySegs [] [] q q' = ⌜q = q'⌝ := rfl

/-- The cons of `dsFacts`, as a rewrite rule. -/
theorem dsFacts_cons [XHost] (w a n : BitVec 64) (kw : List (BitVec 64)) (k : ClassKey)
    (ks : List ClassKey) :
    SlotAux.dsFacts (w :: a :: n :: kw) (k :: ks) =
      (((∀ d ∈ k.ds, d < 2 ^ 32) ∧ RdOK a (4 * k.ds.length)) ∧ SlotAux.dsFacts kw ks) := rfl

/-- The cursor of the padding only moves forward. -/
theorem keyPads_le [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey)
    (qs : List (BitVec 64)) (q q' : BitVec 64) (h : Heap),
    kw.length = 3 * ks.length → (SlotAux.keyPads kw ks qs q q').holds h → q.toNat ≤ q'.toNat
  | [], [], _, _, _, _, _, hh => by
      rw [pads_nil] at hh
      exact Nat.le_of_eq (congrArg BitVec.toNat hh.2)
  | [], _ :: _, _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _, _ :: _, [], _, _, _, _, hh => by
      rw [pads_short] at hh
      exact hh.2.elim
  | w :: a :: n :: kw, k :: ks, q2 :: qs, q, q', h, hlen, hh => by
      have h' : kw.length = 3 * ks.length := by
        simp only [List.length_cons] at hlen; omega
      rw [pads_cons] at hh
      have hfact := pure_of_holds hh
      rw [pure_sepConj] at hh
      obtain ⟨h1, hh⟩ := holds_right hh.2
      obtain ⟨h2, hh⟩ := holds_right hh
      have htail := keyPads_le kw ks qs q2 q' h2 h' hh
      have hf1 := hfact.1
      have hf2 := hfact.2.1
      omega

/-- **The cursor of the segments only moves forward.** The same chain, read off `keySegs` itself, which is
what the region holds before the split. -/
theorem keySegs_le [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64)
    (h : Heap), kw.length = 3 * ks.length → (keySegs kw ks q q').holds h → q.toNat ≤ q'.toNat
  | [], [], _, _, _, _, hh => by
      rw [segs_nil] at hh
      exact Nat.le_of_eq (congrArg BitVec.toNat hh.2)
  | [], _ :: _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; omega
  | w :: a :: n :: kw, k :: ks, q, q', h, hlen, hh => by
      have h' : kw.length = 3 * ks.length := by
        simp only [List.length_cons] at hlen; omega
      rw [SlotAux.keySegs_cons] at hh
      obtain ⟨q2, hh⟩ := hh
      dsimp only at hh
      have hfact := pure_of_holds hh
      rw [pure_sepConj] at hh
      obtain ⟨h1, hh⟩ := holds_right hh.2
      obtain ⟨h2, hh⟩ := holds_right hh
      obtain ⟨h3, hh⟩ := holds_right hh
      have htail := keySegs_le kw ks q2 q' h3 h' hh
      have hf1 := hfact.1
      have hf2 := hfact.2.1
      omega

/-- **`dsFacts` off the padding** (after `SlotAux.keySegs_split`): `base`, `N` is the room's write
permission, the segments run from `q` to `q'` inside it. -/
theorem keyPads_dsFacts [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey)
    (qs : List (BitVec 64)) (q q' : BitVec 64) (base : BitVec 64) (N : Nat) (h : Heap),
    kw.length = 3 * ks.length → (SlotAux.keyPads kw ks qs q q').holds h → WrOK base N →
      base.toNat ≤ q.toNat → q'.toNat - base.toNat ≤ N → SlotAux.dsFacts kw ks
  | [], [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _, _ :: _, [], _, _, _, _, _, _, hh, _, _, _ => by
      rw [pads_short] at hh
      exact hh.2.elim
  | w :: a :: n :: kw, k :: ks, q2 :: qs, q, q', base, N, h, hlen, hh, hwr, hbase, hN => by
      have h' : kw.length = 3 * ks.length := by
        simp only [List.length_cons] at hlen; omega
      rw [pads_cons] at hh
      have hfact := pure_of_holds hh
      rw [pure_sepConj] at hh
      obtain ⟨h1, hh⟩ := holds_right hh.2
      obtain ⟨h2, hh⟩ := holds_right hh
      have htail := keyPads_le kw ks qs q2 q' h2 h' hh
      have hr := SlotAux.round8_ge (4 * k.ds.length)
      have hf1 := hfact.1
      have hf2 := hfact.2.1
      rw [dsFacts_cons]
      refine ⟨⟨hfact.2.2, RdOK.within_wr hwr ?_⟩, ?_⟩
      · have hab : (a - base).toNat = a.toNat - base.toNat := by
          rw [BitVec.toNat_sub]
          have := base.isLt; have := a.isLt
          omega
        rw [hab]
        omega
      · exact keyPads_dsFacts kw ks qs q2 q' base N h2 h' hh hwr (by omega) hN

/-- **`dsFacts` off the segments** (before the split, which is where the region stands when it has to supply
the hypothesis). -/
theorem keySegs_dsFacts [XHost] : ∀ (kw : List (BitVec 64)) (ks : List ClassKey)
    (q q' : BitVec 64) (base : BitVec 64) (N : Nat) (h : Heap),
    kw.length = 3 * ks.length → (keySegs kw ks q q').holds h → WrOK base N →
      base.toNat ≤ q.toNat → q'.toNat - base.toNat ≤ N → SlotAux.dsFacts kw ks
  | [], [], _, _, _, _, _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, _, _, h, _, _, _, _ => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | w :: a :: n :: kw, k :: ks, q, q', base, N, h, hlen, hh, hwr, hbase, hN => by
      have h' : kw.length = 3 * ks.length := by
        simp only [List.length_cons] at hlen; omega
      rw [SlotAux.keySegs_cons] at hh
      obtain ⟨q2, hh⟩ := hh
      dsimp only at hh
      have hfact := pure_of_holds hh
      rw [pure_sepConj] at hh
      obtain ⟨h1, hh⟩ := holds_right hh.2
      obtain ⟨h2, hh⟩ := holds_right hh
      obtain ⟨h3, hh⟩ := holds_right hh
      have htail := keySegs_le kw ks q2 q' h3 h' hh
      have hr := SlotAux.round8_ge (4 * k.ds.length)
      have hf1 := hfact.1
      have hf2 := hfact.2.1
      rw [dsFacts_cons]
      refine ⟨⟨hfact.2.2, RdOK.within_wr hwr ?_⟩, ?_⟩
      · have hab : (a - base).toNat = a.toNat - base.toNat := by
          rw [BitVec.toNat_sub]
          have := base.isLt; have := a.isLt
          omega
        rw [hab]
        omega
      · exact keySegs_dsFacts kw ks q2 q' base N h3 h' hh hwr (by omega) hN

/-- **The region's form of it**: the room's permission as `IbRoomAcc` states it
(`WrOK a.rt (a.rl.toNat - a.rt.toNat)`), the segments inside the room. -/
theorem keySegs_dsFacts_room [XHost] (kw : List (BitVec 64)) (ks : List ClassKey)
    (q q' rt rl : BitVec 64) (h : Heap) (hlen : kw.length = 3 * ks.length)
    (hh : (keySegs kw ks q q').holds h) (hwr : WrOK rt (rl.toNat - rt.toNat))
    (hq : rt.toNat ≤ q.toNat) (hq' : q'.toNat ≤ rl.toNat) : SlotAux.dsFacts kw ks :=
  keySegs_dsFacts kw ks q q' rt (rl.toNat - rt.toNat) h hlen hh hwr hq (by omega)

/-! ## The call rule's `hl` -/

end ConLecheX86.Prove.F11.G4.Part144.CbcDs
