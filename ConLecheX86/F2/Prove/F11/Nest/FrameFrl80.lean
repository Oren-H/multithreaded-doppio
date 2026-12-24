-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Nest.Frame
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.F2.Prove.F11.Nest.FrameNames
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Frame
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Frame

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

section Helpers80

variable [XHost]

/-- The KEY's record, opened (as `sat_grpRO`): its three words and its ds list. -/
theorem sat_keyPRO80 {A : BitVec 64} {k : NestKey} {nPc : Nat} {Q : SepProp} {m : DataMem}
    (h : m ⊨ KeyPRO A k nPc ∗ Q) :
    ∃ kw : List (BitVec 64), ((kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc) ∧
      m ⊨ ((A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds) ∗ Q := by
  unfold KeyPRO at h
  rw [sepExists_sepConj_left] at h
  obtain ⟨kw, hw⟩ := sat_sepExists h
  rw [sepConj_assoc] at hw
  obtain ⟨hf, hm⟩ := sat_pure hw
  exact ⟨kw, hf, hm⟩

theorem wpS_split2_80 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B P F : SepProp} (h1 : P ⊢ A ∗ (B ∗ F))
    (h : wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ F)))) : wpS p Q E s (SepProp.Satisfies P) :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent h1 h

/-- The KEY's record closed again: the inverse of `sat_keyPRO80`, as `grpRO_close` is of `sat_grpRO`. -/
theorem keyPRO_close80 {A : BitVec 64} {k : NestKey} {nPc : Nat} {kw : List (BitVec 64)}
    (hf : (kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc) :
    ((A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds) ⊢ KeyPRO A k nPc := by
  unfold KeyPRO
  exact entails_trans (pure_intro hf)
    (sepExists_intro (P := fun kw : List (BitVec 64) =>
      ⌜(kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
        (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc⌝ ∗
      (A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds) kw)

theorem pts32_region80 (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h
  simp only [bytesW_length, Width.bytes] at h
  exact h

theorem words32_region80 : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    IbList a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    show X86WP.Heap.pointsToWords32 a [] ⊢ _
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | v :: vs, a, hk => by
    show X86WP.Heap.pointsToWords32 a (v :: vs) ⊢ _
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at hk; lia)]
    exact sepConj_mono (pts32_region80 a v)
      (words32_region80 vs (a + 4#64) (by simp only [List.length_cons] at hk; lia))

theorem span_grow80 {a t : BitVec 64} {vs : List (BitVec 32)}
    (hat : a.toNat ≤ t.toNat) (h4 : 4 * vs.length ≤ 2 ^ 64)
    (htop : (t + BitVec.ofNat 64 (round8 (4 * vs.length))).toNat = t.toNat + round8 (4 * vs.length)) :
    RoomBytes a (t.toNat - a.toNat) ∗ (IbList t vs ∗
        memRegion (t + BitVec.ofNat 64 (4 * vs.length)) (round8 (4 * vs.length) - 4 * vs.length)) ⊢
      RoomBytes a ((t + BitVec.ofNat 64 (round8 (4 * vs.length))).toNat - a.toNat) := by
  have hr : 4 * vs.length ≤ round8 (4 * vs.length) := by unfold round8; lia
  have ha := a.isLt
  have ht := (t + BitVec.ofNat 64 (round8 (4 * vs.length))).isLt
  rw [htop, show t.toNat + round8 (4 * vs.length) - a.toNat =
      (t.toNat - a.toNat) + round8 (4 * vs.length) by lia,
    roomBytes_split a (t.toNat - a.toNat) (round8 (4 * vs.length)) (by lia),
    add_sub_toNat_self hat]
  refine sepConj_mono_right (entails_trans (sepConj_mono_left (words32_region80 vs t h4))
    (entails_trans ?_ (memRegion_entails_roomBytes t (round8 (4 * vs.length)))))
  have e := memRegion_split t (4 * vs.length) (round8 (4 * vs.length) - 4 * vs.length) (by lia)
  rw [show 4 * vs.length + (round8 (4 * vs.length) - 4 * vs.length) = round8 (4 * vs.length) by lia] at e
  rw [e]
  exact entails_refl _

theorem span_cts80 {a t c u : BitVec 64} {n : Nat} {cw : List (BitVec 64)}
    (hat : a.toNat ≤ t.toNat) (htc : t.toNat ≤ c.toNat)
    (hcu : c.toNat + 8 + 8 * cw.length ≤ u.toNat) (hcwl : 8 * cw.length ≤ 2 ^ 64) :
    RoomBytes a (t.toNat - a.toNat) ∗ (memRegion t (c.toNat - t.toNat) ∗
        (((c ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((c + 8#64) ↦₆₄ᵣ* cw)) ∗
          memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length))
            (u.toNat - (c.toNat + 8 + 8 * cw.length)))) ⊢
      RoomBytes a (u.toNat - a.toNat) := by
  have hu := u.isLt
  have hdn : (c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat = c.toNat + 8 + 8 * cw.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 + 8 * cw.length) (by lia),
      Nat.mod_eq_of_lt (by lia)]
    lia
  have hrec : ((c ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((c + 8#64) ↦₆₄ᵣ* cw)) ⊢
      RoomBytes c ((c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat - c.toNat) := by
    rw [hdn, show c.toNat + 8 + 8 * cw.length - c.toNat = 8 + 8 * cw.length by lia,
      roomBytes_split c 8 (8 * cw.length) (by lia)]
    exact sepConj_mono (roomBytes_of_word64RO c _) (roomBytes_of_words64RO (c + 8#64) cw hcwl)
  have hlast : memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length))
      (u.toNat - (c.toNat + 8 + 8 * cw.length)) ⊢
      RoomBytes (c + BitVec.ofNat 64 (8 + 8 * cw.length))
        (u.toNat - (c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat) := by
    rw [hdn]
    exact memRegion_entails_roomBytes _ _
  exact entails_trans (sepConj_mono_right (sepConj_mono (memRegion_span t c)
      (sepConj_mono hrec hlast)))
    (roomBytes_seq4 hat htc (by rw [hdn]; lia) (by rw [hdn]; lia))

/-- A pure factor behind the first conjunct. -/
theorem sat_pure_mid80 {φ : Prop} {A X : SepProp} {m : DataMem} (h : m ⊨ A ∗ (⌜φ⌝ ∗ X)) :
    φ ∧ m ⊨ A ∗ X := by
  rw [← sepConj_assoc, sepConj_comm A ⌜φ⌝, sepConj_assoc] at h
  exact sat_pure h

theorem bv_add_ofNat80 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (m + n) = a + BitVec.ofNat 64 m + BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- Thirty-two owned bytes are four 64-bit cells. -/
theorem region32_cells80 (A : BitVec 64) :
    memRegion A 32 ⊢ ∃∗ v3 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v0 : BitVec 64,
      (A ↦₆₄ v0) ∗ ((A + 8#64) ↦₆₄ v1) ∗ ((A + 16#64) ↦₆₄ v2) ∗ ((A + 24#64) ↦₆₄ v3) := by
  rw [split8 (a := A) (a' := A + 8#64) (m := 32) (n := 24) rfl rfl (by decide),
    split8 (a := A + 8#64) (a' := A + 16#64) (m := 24) (n := 16) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := A + 16#64) (a' := A + 24#64) (m := 16) (n := 8) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
  refine entails_trans (sepConj_mono (memRegion_eight _) (sepConj_mono (memRegion_eight _)
    (sepConj_mono (memRegion_eight _) (memRegion_eight _)))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  all_goals exact entails_refl _

/-- Four read-only cells side by side are a read-only word list. -/
theorem cells_wordsRO80 (A h0 h1 h2 h3 : BitVec 64) :
    (A ↦₆₄ᵣ h0) ∗ ((A + 8#64) ↦₆₄ᵣ h1) ∗ ((A + 16#64) ↦₆₄ᵣ h2) ∗ ((A + 24#64) ↦₆₄ᵣ h3) ⊢
      A ↦₆₄ᵣ* [h0, h1, h2, h3] := by
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
  rw [show A + 8#64 + 8#64 = A + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show A + 16#64 + 8#64 = A + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  all_goals exact entails_refl _

/-- The four cells of a hole, frozen. -/
theorem lends_cells80 (A h0 h1 h2 h3 : BitVec 64) :
    Lends ((A ↦₆₄ h0) ∗ ((A + 8#64) ↦₆₄ h1) ∗ ((A + 16#64) ↦₆₄ h2) ∗ ((A + 24#64) ↦₆₄ h3))
      ((A ↦₆₄ᵣ h0) ∗ ((A + 8#64) ↦₆₄ᵣ h1) ∗ ((A + 16#64) ↦₆₄ᵣ h2) ∗ ((A + 24#64) ↦₆₄ᵣ h3)) :=
  Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
    (Lends.sepConj (Lends.pointsTo64 _ _) (Lends.pointsTo64 _ _)))

/-- The next hole's 32 bytes taken off the bottom of the holes' room, as four owned cells. -/
theorem sat_hole_open80 {m : DataMem} {A : BitVec 64} {n : Nat} {F : SepProp} (hn : 32 ≤ n) (hb : n ≤ 2 ^ 64)
    (h : m ⊨ memRegion A n ∗ F) :
    ∃ v0 v1 v2 v3 : BitVec 64, m ⊨ (((A ↦₆₄ v0) ∗ ((A + 8#64) ↦₆₄ v1) ∗ ((A + 16#64) ↦₆₄ v2) ∗
      ((A + 24#64) ↦₆₄ v3)) ∗ memRegion (A + 32#64) (n - 32)) ∗ F := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 32 + k := ⟨n - 32, by lia⟩
  rw [memRegion_split A 32 k hb] at h
  rw [Nat.add_sub_cancel_left]
  have h2 := SepProp.Satisfies.mono (sepConj_mono_left (sepConj_mono_left (region32_cells80 A))) h
  simp only [sepExists_sepConj] at h2
  obtain ⟨v3, h2⟩ := sat_sepExists h2
  obtain ⟨v2, h2⟩ := sat_sepExists h2
  obtain ⟨v1, h2⟩ := sat_sepExists h2
  obtain ⟨v0, h2⟩ := sat_sepExists h2
  exact ⟨v0, v1, v2, v3, h2⟩

/-- The part of the assertion a block does not touch, named by a variable (the stepper's picks then do not
search it). -/
theorem sat_hide80 {m : DataMem} {P A F : SepProp} (h : m ⊨ P) (he : P ⊢ A ∗ F) :
    ∃ F0 : SepProp, F0 = F ∧ m ⊨ A ∗ F0 :=
  ⟨F, rfl, SepProp.Satisfies.mono he h⟩

/-- What `ib_pi_binders` hands back, opened: the list, the body, the model's equation and the room's facts. -/
theorem sat_post_pb80 {m : DataMem} {A B F : SepProp} {S base top lim : BitVec 64}
    {φ : List Handle → Handle → Prop}
    (h : m ⊨ A ∗ ((∃∗ bs : List Handle, ∃∗ r : Handle, ⌜φ bs r⌝ ∗ (B ∗ G0.IbOut S base top lim bs)) ∗ F)) :
    ∃ bs r, φ bs r ∧ G0.IbRoomGrow base top (round8 (4 * bs.length)) lim ∧
      m ⊨ A ∗ ((B ∗ (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * bs.length))) lim ∗
        IbList top (G0.cells32 bs) ∗
        memRegion (top + BitVec.ofNat 64 (4 * bs.length)) (round8 (4 * bs.length) - 4 * bs.length))) ∗ F) := by
  simp only [sepExists_sepConj, sepConj_sepExists] at h
  obtain ⟨bs, h⟩ := sat_sepExists h
  obtain ⟨r, h⟩ := sat_sepExists h
  rw [sepConj_assoc] at h
  obtain ⟨hφ, h⟩ := sat_pure_mid80 h
  unfold G0.IbOut at h
  rw [sepConj_pure_left_comm B, sepConj_assoc] at h
  obtain ⟨hok, h⟩ := sat_pure_mid80 h
  exact ⟨bs, r, hφ, hok, h⟩

/-- A frozen region with the rest beside it (`sat_freeze` with nothing in the middle). -/
theorem sat_freeze80' {Own Lent R : SepProp} {m : DataMem} (hl : Lends Own Lent) (h : m ⊨ Own ∗ R) :
    m ⊨ Lent ∗ R := by
  have h1 : m ⊨ (Own ∗ emp) ∗ R := by rw [sepConj_emp]; exact h
  have h2 := sat_freeze hl h1
  rwa [sepConj_emp] at h2

/-- The slot list after `addq $8, 56(%rbp); subq $1, 64(%rbp)`: the other slots unchanged. -/
theorem getD_set78_80 (w : List (BitVec 64)) (a b : BitVec 64) (k : Nat) (h7 : k ≠ 7) (h8 : k ≠ 8) :
    ((w.set 7 a).set 8 b).getD k 0#64 = w.getD k 0#64 := by
  rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 k _ h8, ConLecheX86.Prove.F11.Nest.getD_set_ne _ 7 k _ h7]

theorem round8_mod80 (n : Nat) : round8 n % 8 = 0 := by unfold round8; lia

/-- `round8 a` still fits under a multiple-of-eight bound that `a` fits under. -/
theorem round8_le80 {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by unfold round8; lia

theorem roomAcc_mono80 {S t t' l : BitVec 64} (h : IbRoomAcc S t l) (h1 : t.toNat ≤ t'.toNat)
    (h2 : t'.toNat ≤ l.toNat) : IbRoomAcc S t' l := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨a1, a2, a3, ?_⟩
  have := a4.sub (t'.toNat - t.toNat) (l.toNat - t'.toNat) (by lia)
  have e : t + BitVec.ofNat 64 (t'.toNat - t.toNat) = t' := by
    apply BitVec.eq_of_toNat_eq
    have := t'.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t'.toNat - t.toNat) (by lia)]
    lia
  rwa [e] at this

theorem ctsROL_of_ro80 {X : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop}
    (hrep : CsRep cs cw) (hlps : CsLps Loc cs cw) (h24 : 24 * cs.length + 8 < 2 ^ 64)
    (h64 : cs.length < 2 ^ 64) (hrd : RdOK X 8) (hrd8 : RdOK (X + 8#64) (8 * cw.length)) :
    ((X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗ ((X + 8#64) ↦₆₄ᵣ* cw)) ⊢ CtsROL Loc X cs := by
  unfold CtsROL
  refine entails_trans ?_ (pure_intro ⟨h64, hrd, h24⟩)
  refine sepConj_mono_right ?_
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro cw)
  exact pure_intro ⟨hrep, hlps, hrd8⟩

/-- **The holes list as `ib_alloc` handed it over**: `round8 (4 g)` owned bytes are the cut's
`HolesOut` with no fvar written yet. -/
theorem holesOut_nil80 (A : BitVec 64) (g : Nat) : memRegion A (round8 (4 * g)) ⊢ HolesOut A g [] := by
  unfold HolesOut
  simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, X86WP.Heap.pointsToWords32_nil,
    emp_sepConj]
  exact entails_refl _

/-- The holes of a PROG with one more at the end. -/
theorem holesNRO_snoc80 : ∀ (H : BitVec 64) (l : List NestHole) (h : NestHole) (H' : BitVec 64),
    H' = H + BitVec.ofNat 64 (32 * l.length) → HolesNRO H l ∗ HoleNRO H' h ⊢ HolesNRO H (l ++ [h])
  | H, [], h, H', hH => by
    subst hH
    simp only [HolesNRO, List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sepConj,
      sepConj_emp]
    all_goals exact entails_refl _
  | H, a :: l, h, H', hH => by
    simp only [HolesNRO, List.cons_append]
    rw [sepConj_assoc]
    refine sepConj_mono_right (holesNRO_snoc80 (H + 32#64) l h H' ?_)
    rw [hH, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (32 * l.length) 32, bv_add_ofNat80]

/-- **The new PROG segment one hole further**: the hole written at `H` (the bottom of the room) joins the holes. -/
theorem partSeg_snoc80 {P2 H : BitVec 64} {prog nhs : List NestHole} {hole : NestHole} {g n : Nat}
    (hH : H = P2 + 8#64 + BitVec.ofNat 64 (32 * (prog.length + nhs.length)))
    (hn : n = 32 * (g - (nhs.length + 1))) (hR : RdOK P2 8) :
    (P2 ↦₆₄ᵣ BitVec.ofNat 64 (prog.length + g)) ∗ HolesNRO (P2 + 8#64) (prog ++ nhs) ∗ HoleNRO H hole ∗
      memRegion (H + 32#64) n ⊢ PartSeg P2 prog (nhs ++ [hole]) g := by
  subst hn
  unfold PartSeg
  refine entails_trans ?_ (pure_intro hR)
  rw [← List.append_assoc]
  have hs := holesNRO_snoc80 (P2 + 8#64) (prog ++ nhs) hole H (by rw [hH, List.length_append])
  have e2 : P2 + 8#64 + BitVec.ofNat 64 (32 * (prog.length + (nhs ++ [hole]).length)) = H + 32#64 := by
    rw [hH, List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one,
      bv_add_ofNat80 (P2 + 8#64)]
  rw [e2, List.length_append, List.length_singleton]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left hs))
  xent

/-- `piBinders` keeps at most `fuel` binders. -/
theorem piBinders_len80 {I : IndCtx RState} : ∀ (fuel : Nat) {h : Handle} {σ σ' : RState} {bs : List Handle}
    {r : Handle}, @piBinders RState I fuel h σ = .ok ((bs, r), σ') → bs.length ≤ fuel
  | 0, _, _, _, _, _, hr => nomatch hr
  | fuel + 1, h, σ, σ', bs, r, hr => by
    have e1 : @piBinders RState I (fuel + 1) h σ = ((@tagOf RState I h) σ) >>= fun p =>
        (if p.1 == ETag.forallE then do
          match ← @viewBind RState I h with
          | none => failDanglingE
          | some (ty, b) => do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e)
        else pure ([], h) : AM RState (List Handle × Handle)) p.2 := rfl
    rw [e1] at hr
    rcases ht : (@tagOf RState I h) σ with _ | ⟨tg, σa⟩
    · rw [ht] at hr; exact nomatch hr
    rw [ht] at hr
    change (if tg == ETag.forallE then _ else _ : AM RState (List Handle × Handle)) σa = _ at hr
    split at hr
    · change ((@viewBind RState I h) σa >>= fun p => (match p.1 with
          | none => failDanglingE
          | some (ty, b) => (do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e) : AM RState (List Handle × Handle))) p.2) = _ at hr
      rcases hv : (@viewBind RState I h) σa with _ | ⟨ob, σb⟩
      · rw [hv] at hr; exact nomatch hr
      rw [hv] at hr
      change (match ob with
          | none => failDanglingE
          | some (ty, b) => (do
            let (bs, e) ← @piBinders RState I fuel b
            pure (ty :: bs, e) : AM RState (List Handle × Handle))) σb = _ at hr
      rcases ob with _ | ⟨ty, b⟩
      · exact nomatch hr
      change ((@piBinders RState I fuel b) σb >>= fun p => (pure (ty :: p.1.1, p.1.2) : AM RState _) p.2) = _ at hr
      rcases hb : (@piBinders RState I fuel b) σb with _ | ⟨⟨bs', r'⟩, σc⟩
      · rw [hb] at hr; exact nomatch hr
      rw [hb] at hr
      have := piBinders_len80 fuel hb
      change Except.ok ((ty :: bs', r'), σc) = _ at hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1.1]
      simp only [List.length_cons]; lia
    · simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1.1]; simp

theorem bind_ok_inv80 {σ ε α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {r : β} (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem bind_ok80 {σ ε α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s s₁ s' : σ} {a : α} {r : β} (hx : x s = .ok (a, s₁)) (hf : f a s₁ = .ok (r, s')) :
    (x >>= f) s = .ok (r, s') := by
  simp only [bind, StateT.bind]
  rw [hx]
  exact hf

theorem mapM_take_succ80 {α β σ ε : Type} (f : α → StateT σ (Except ε) β) (l : List α) (i : Nat)
    (hi : i < l.length) {s s1 s2 : σ} {vs : List β} {v : β}
    (h1 : (l.take i).mapM f s = .ok (vs, s1)) (h2 : f l[i] s1 = .ok (v, s2)) :
    (l.take (i + 1)).mapM f s = .ok (vs ++ [v], s2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, bind, StateT.bind, Pure.pure, StateT.pure, Except.bind] at h1 ⊢
  rw [h1]
  simp only [h2]
  rfl

/-- The knot form's cells besides the arena's 32-bit units. -/
def KRestFr (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_eqFr (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRestFr V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KRestFr, sepConj_assoc]

end Helpers80

section Model80

variable [XHost] (T : TierI)

/-- **The model one entry further**: `piBinders` of the `i`-th entry's type makes the `i`-th new hole. -/
theorem frlModel_step80 {x : IArgs T NFA} {i : Nat} {nhs : List NestHole} {σj : RState}
    (hi : i < x.a.grp.length) {bs : List Handle} {r : Handle}
    (hm : FrlModel T x i nhs σj)
    (hpb : @piBinders RState T.I coreWalkFuel x.a.grp[i].2 σj = .ok ((bs, r), σj)) :
    FrlModel T x (i + 1)
      (nhs ++ [{ key := ⟨x.a.grp[i].1, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs.length }]) σj := by
  unfold FrlModel at hm ⊢
  obtain ⟨u, σ1, h1, h2⟩ := bind_ok_inv80 hm
  refine bind_ok80 h1 ?_
  refine mapM_take_succ80 _ _ i hi h2 ?_
  rcases hg : x.a.grp[i] with ⟨c0, ty⟩
  simp only [hg] at hpb
  simp only [bind, StateT.bind]
  rw [hpb]
  rfl

theorem holesModel_zero80 {x : IArgs T NFA} {nhs : List NestHole} {σj σ' : RState} {cs : List (CValH × Nat)}
    (hm : FrlModel T x x.a.grp.length nhs σj)
    (hc : @nestGroupCtors RState T.I x.fe x.a.nPc (x.a.grp.map (fun p : Handle × Handle => p.1)) [] σj =
      .ok (cs, σ')) :
    HolesModel T x 0 nhs cs [] σ' := by
  unfold FrlModel at hm
  unfold HolesModel
  rw [List.take_of_length_le (Nat.le_refl _)] at hm
  obtain ⟨u, σ1, h1, h2⟩ := bind_ok_inv80 hm
  refine bind_ok80 h1 ?_
  refine bind_ok80 h2 ?_
  refine bind_ok80 hc ?_
  rfl

end Model80

section Seg80

variable [XHost]

/-- The new PROG segment with all its holes is a PROG, read-only. -/
theorem partSeg_full80 {P2 : BitVec 64} {prog nhs : List NestHole} {g : Nat} (hl : nhs.length = g)
    (hs : prog.length + g < 2 ^ 64) : PartSeg P2 prog nhs g ⊢ ProgRO P2 (prog ++ nhs) := by
  subst hl
  unfold PartSeg ProgRO
  rw [Nat.sub_self, Nat.mul_zero, memRegion_zero, sepConj_emp]
  refine entails_trans ?_ (sepExists_intro (BitVec.ofNat 64 (prog.length + nhs.length)))
  refine pure_elim fun hR => ?_
  refine pure_intro ⟨?_, hR⟩
  rw [BitVec.toNat_ofNat, List.length_append]
  exact Nat.mod_eq_of_lt hs

end Seg80

syntax "xcallIE80 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE80 $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section Regions80

variable [XHost] (T : TierI) (c : Nat)

variable (nd f : Nat)

/-- The placement of the block `ib_nest_frame__ctors` in the function's code. -/
theorem code_ctors80 {k : Nat} (hk : XInfixAt fnIbNestFrame k) :
    XInfixAt PosFileCode.b37 (k + PosFileCode.b31.length + PosFileCode.b32.length + PosFileCode.b33.length +
      PosFileCode.b34.length + PosFileCode.b35.length + PosFileCode.b36.length) := by
  unfold fnIbNestFrame at hk
  iterate 3 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 16000000 in
theorem r_frl80 {k : Nat} (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt fnIbNestFrame k)
    (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (hgc : (groupCtorsC T EL c).Meets 0 (Kraken.Labels.label! "ib_nest_group_ctors"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (nhs : List NestHole) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.frl i σj xj φj rtj w nhs) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h13⟩, hcom, hwl, ⟨hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt, hroom⟩,
    hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv⟩ := hpre
  have hcom0 := hcom
  obtain ⟨hS, hB, hal16, hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive,
    hwf, -, -, hgnm, -⟩ := hcom
  have hnm : ∀ g ∈ x.a.grp, IsNameN x.σ.store g.1 := hgnm
  have hsl : cStackSlack = 331776 := rfl
  have h240 : x.lo.toNat + 240 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ : StackAt 240 t.regs.rsp.toBitVec := harea.guard h240
  have hRb : RdOK s.regs.rbp.toBitVec 240 := by
    rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hWb : WrOK s.regs.rbp.toBitVec 240 := by
    rw [hbp]; exact hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  refine wpS_split2_80 (A := GrpRO x.a.G x.a.grp) (B := KeyPRO x.a.K x.a.key x.a.nPc)
    (by simp only [XC]; xent) ?_
  intro m0 hm0
  obtain ⟨gw, hgw, hm1⟩ := sat_grpRO hm0
  rw [sepConj_left_comm] at hm1
  obtain ⟨kw, hkw, hm2⟩ := sat_keyPRO80 hm1
  refine (show wpS _ _ _ s (SepProp.Satisfies _) from ?_) m0 hm2
  clear hm0 hm1 hm2 hmem
  obtain ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩ := hkw
  obtain ⟨hgl, hge, hgr, hgsz⟩ := hgw
  have hRk : RdOK s.regs.r13.toBitVec 24 := by rw [h13]; exact hkr
  rw [← h13]
  simp only [FrameF]
  have htl := t.regs.rsp.toBitVec.isLt
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 232 := by
    rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo2 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - x.lo.toNat) = x.lo := by
    apply BitVec.eq_of_toNat_eq
    have := x.lo.isLt; have := s.regs.rsp.toBitVec.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := s.regs.rsp.toBitVec.toNat - x.lo.toNat) (by lia)]
    lia
  have hid := fun (_ : Unit) => (⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc,
    hext, hφ, hext_pk, hrt, hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv,
    hcom0, hS, hB, hal16, hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf,
    hgnm, hnm, hsl, h240, hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2⟩ : _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hile hnl hmod hw8
    hw7 h12 hw0 hw1 hw2 hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx hracc
    hnsacc hnsroom hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp hlo2
  xstep 4
  all_goals (refine match hid () with
    | ⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt,
      hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16,
      hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm, hsl, h240,
      hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2⟩ => ?_; clear hid)
  rotate_right 1
  ·
    rename_i hb8
    have hig : i < x.a.grp.length := by
      rcases Nat.lt_or_ge i x.a.grp.length with hc | hc
      · exact hc
      · have h0 : w.getD 8 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hw8, BitVec.toNat_zero]; lia)
        rw [h0] at hb8
        exact absurd hb8 (by decide)
    have hRg : RdOK (w.getD 7 0#64) 8 := by
      have := RdOK.sub hgr (8 + 8 * i) 8 (by lia)
      rwa [bv_add_ofNat80, ← hw7] at this
    have hr12 : s.regs.r12.toBitVec = w.getD 5 0#64 + 8#64 + BitVec.ofNat 64 (32 * (x.a.prog.length + i)) := by
      rw [h12, bv_add_ofNat80]
    have hrtl := rtj.isLt
    have hr12n : s.regs.r12.toBitVec.toNat = (w.getD 5 0#64).toNat + (8 + 32 * (x.a.prog.length + i)) := by
      rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 + 32 * (x.a.prog.length + i)) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have hWr : WrOK s.regs.r12.toBitVec 32 := by
      refine hracc.2.2.2.within ?_
      have := hroom.le2
      have := x.rt.isLt
      rw [BitVec.toNat_sub]
      lia
    have hge_i := hge i hig
    have hlw : LiveE σj.store x.a.grp[i].2 := LiveE.ext hext (hlive _ (List.getElem_mem hig))
    intro mm hmm
    rw [WordList.wordsRO_cell (x.a.G + 8#64) gw i (by lia), ← hw7] at hmm
    simp only [PartSeg] at hmm
    rw [hnl, ← hr12] at hmm
    obtain ⟨hRP2, hmm⟩ := sat_pure (SepProp.Satisfies.mono
      (show _ ⊢ ⌜RdOK (w.getD 5 0#64) 8⌝ ∗ _ by xent) hmm)
    obtain ⟨v0, v1, v2, v3, hmm⟩ := sat_hole_open80 (by lia) (by lia)
      (SepProp.Satisfies.mono
        (show _ ⊢ memRegion s.regs.r12.toBitVec (32 * (x.a.grp.length - i)) ∗ _ by xent) hmm)
    obtain ⟨F0, hF0, hmm⟩ := sat_hide80
      (A := ((s.regs.r12.toBitVec ↦₆₄ v0) ∗ ((s.regs.r12.toBitVec + 8#64) ↦₆₄ v1) ∗
        ((s.regs.r12.toBitVec + 16#64) ↦₆₄ v2) ∗ ((s.regs.r12.toBitVec + 24#64) ↦₆₄ v3)) ∗
        (s.regs.r13.toBitVec ↦₆₄ᵣ* kw) ∗ (w.getD 7 0#64 ↦₆₄ᵣ gw.getD i 0#64) ∗ (s.regs.rbp.toBitVec ↦₆₄* w) ∗
        KCells T.V x.S x.B xj ∗ IbRoom x.S x.rb rtj x.rl ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))
      hmm (by xent)
    refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) mm hmm
    clear hmm
    have hid := fun (_ : Unit) => (⟨hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc,
      hext, hφ, hext_pk, hrt, hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2,
      henv, hcom0, hS, hB, hal16, hneed, harea, hslack, hφtop, hracc, hhi, hnm, hsl, h240, hsr, hsw, hkn, hkc, hkv,
      hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hr12, hrtl, hr12n, hge_i, hlw, hRP2, hmm, hF0⟩ : _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hile hnl hmod
      hw8 hw7 h12 hw0 hw1 hw2 hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx
      hracc hnsacc hnsroom hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp
      hlo2 hb8 hr12 hrtl hr12n hge_i hlw hRP2 hmm hF0
    xstep 11
    all_goals (refine match hid () with
      | ⟨hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt, hroom,
        hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16,
        hneed, harea, hslack, hφtop, hracc, hhi, hnm, hsl, h240, hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr,
        hgsz, htl, hrsp, hlo2, hb8, hr12, hrtl, hr12n, hge_i, hlw, hRP2, hmm, hF0⟩ => ?_; clear hid)
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 (gw.getD i 0#64 >>> 32))).toNat = x.a.grp[i].2 := by
      have := hge_i.2
      simp only [hi32, BitVec.toNat_setWidth] at this ⊢
      lia
    xcallRe hpb with (⟨σj, xj.img, x.rb, rtj, x.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState)
    case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hlo2, h14, h15, hS, hB, KCells_eqFr]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hargs =>
      refine ⟨?_, ?_, hroom⟩
      · rw [T.store_eq]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hrdi, T.store_eq]; exact hlw
    case hacc =>
      refine ⟨?_, ?_⟩
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h15, hB]; exact hkacc.1.2.1
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, hS]; exact roomAcc_mono80 hracc hrt hroom.le2
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 240#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hend =>
      intro ra' a' s' hends hm'
      subst hF0
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ?_, ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
      · simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using h14
      · simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using h15
      · simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using hkept
    case hret =>
      intro s1 hres1
      obtain ⟨bs, r, hpb1, hrax1, hrdx1, hrcx1⟩ := hres1
      intro mm hmm
      simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC] at hmm
      obtain ⟨bs', r', hpb2, hgrow, hmm⟩ := sat_post_pb80 hmm
      have hbb : bs' = bs := by
        have e := hpb2.symm.trans hpb1
        simp only [Except.ok.injEq, Prod.mk.injEq] at e
        exact e.1.1
      subst hbb
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, ConLecheX86.F2.Prove.F11.G0.Arena] at hpb1 hrcx1 hmm
      rw [hrdi] at hpb1
      rw [h14, hS, h15, hB, hlo2] at hmm
      have hbs32 : bs'.length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (piBinders_len80 _ hpb1) (by unfold coreWalkFuel; lia)
      refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) mm hmm
      clear hmm
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have htop' : (rtj + BitVec.ofNat 64 (round8 (4 * bs'.length))).toNat = rtj.toNat + round8 (4 * bs'.length) := by
        have h1 := hgrow.nowrap; have h2 := x.rl.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * bs'.length)) (by lia),
          Nat.mod_eq_of_lt (by lia)]
      have hW5 := getD_set78_80 w (w.getD 7 0#64 + 8#64) ((w.set 7 (w.getD 7 0#64 + 8#64)).getD 8 0#64 - 1#64) 5
        (by decide) (by decide)
      have hW7 : ((w.set 7 (w.getD 7 0#64 + 8#64)).set 8
          ((w.set 7 (w.getD 7 0#64 + 8#64)).getD 8 0#64 - 1#64)).getD 7 0#64 = w.getD 7 0#64 + 8#64 := by
        rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 7 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_eq _ 7 _ (by lia)]
      have hW8 : ((w.set 7 (w.getD 7 0#64 + 8#64)).set 8
          ((w.set 7 (w.getD 7 0#64 + 8#64)).getD 8 0#64 - 1#64)).getD 8 0#64 = w.getD 8 0#64 - 1#64 := by
        rw [ConLecheX86.Prove.F11.Nest.getD_set_eq _ 8 _ (by rw [length_set]; lia), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 7 8 _ (by decide)]
      have hid := fun (_ : Unit) => (⟨hal, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext,
        hφ, hext_pk, hrt, hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv,
        hcom0, hS, hB, hal16, hneed, harea, hslack, hφtop, hracc, hhi, hnm, hsl, h240, hkn, hkc, hkv, hkd, hkr, hgl,
        hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hr12, hrtl, hr12n, hge_i, hRP2, hF0, hrax1, hrdx1, hmm, hgrow, hpb1,
        hrcx1, hbs32, htop', hW5, hW7, hW8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hile hnl hmod
        hw8 hw7 h12 hw0 hw1 hw2 hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hslack hφtop hracc hhi hnm
        hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp hlo2 hb8 hr12 hrtl hr12n hge_i hlw hRP2 hF0
        hrdi hrax1 hrdx1 hmm hpb2 hgrow hpb1 hrcx1 hbs32 htop' hW5 hW7 hW8
      xrun hk
      all_goals (refine match hid () with
        | ⟨hal, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt, hroom,
          hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16,
          hneed, harea, hslack, hφtop, hracc, hhi, hnm, hsl, h240, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz,
          htl, hrsp, hlo2, hb8, hr12, hrtl, hr12n, hge_i, hRP2, hF0, hrax1, hrdx1, hmm, hgrow, hpb1, hrcx1, hbs32,
          htop', hW5, hW7, hW8⟩ => ?_; clear hid)
      xcut (.frl (i + 1) σj xj φj (rtj + BitVec.ofNat 64 (round8 (4 * bs'.length)))
        ((w.set 7 (w.getD 7 0#64 + 8#64)).set 8 ((w.set 7 (w.getD 7 0#64 + 8#64)).getD 8 0#64 - 1#64))
        (nhs ++ [{ key := ⟨x.a.grp[i].1, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs'.length }]))
      case pre =>
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcom0, ?_, ⟨hrep, hgeo, hkacc, hext, hφ, hext_pk, ?_, hgrow.toIbRoomOK⟩,
          ?_, ?_, frlModel_step80 T hig hmod hpb1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsz, ?_, ?_⟩
        · exact hsp
        · first | rfl | exact hdf | trivial
        · exact hkept
        · exact h14
        · exact h15
        · exact hbx
        · exact hbp
        · exact h13
        · simp only [List.length_set, hwl]
        · rw [htop']; lia
        · lia
        · simp only [List.length_append, List.length_singleton, hnl]
        · rw [hW8]
          have := hw8
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hW7, hw7, show 8 * (i + 1) = 8 * i + 8 by lia, bv_add_ofNat80 (x.a.G + 8#64) (8 * i) 8]
        · rw [hW5, h12, show 8 + 32 * (x.a.prog.length + (i + 1)) = 8 + 32 * (x.a.prog.length + i) + 32 by lia,
            bv_add_ofNat80 (w.getD 5 0#64) (8 + 32 * (x.a.prog.length + i)) 32]
        · rw [getD_set78_80 _ _ _ 0 (by decide) (by decide)]; exact hw0
        · rw [getD_set78_80 _ _ _ 1 (by decide) (by decide)]; exact hw1
        · rw [getD_set78_80 _ _ _ 2 (by decide) (by decide)]; exact hw2
        · rw [getD_set78_80 _ _ _ 3 (by decide) (by decide)]; exact hw3
        · rw [getD_set78_80 _ _ _ 4 (by decide) (by decide)]; exact hw4
        · rw [hW5, htop']; lia
        ·
          refine ⟨?_, henv⟩
          rw [hW5]; exact hP2
      case mem =>
        subst hF0
        generalize hC0 : putW (putW v0 0 Width.W32 (BitVec.setWidth 32 (gw.getD i 0#64))) 4 Width.W32
          (BitVec.setWidth 32 (kw.getD 0 0#64 >>> 32)) = C0 at hm
        generalize hC2 : BitVec.setWidth 64 (BitVec.setWidth 32 (kw.getD 2 0#64 >>> 0)) = C2 at hm
        generalize hC3 : putW (putW v3 0 Width.W32 (BitVec.setWidth 32 (w.getD 2 0#64))) 4 Width.W32
          (BitVec.setWidth 32 s1.regs.rcx.toBitVec) = C3 at hm
        have hf0 : (lo32 [C0, kw.getD 1 0#64, C2, C3] 0).toNat = x.a.grp[i].1 := by
          show (BitVec.setWidth 32 C0).toNat = _
          rw [← hC0, ConLecheX86.Prove.Walk.lo_putW4, ConLecheX86.Prove.Walk.lo_putW0]
          exact hge_i.1
        have hf1 : (hi32 [C0, kw.getD 1 0#64, C2, C3] 0).toNat = x.a.key.lvls := by
          show (BitVec.setWidth 32 (C0 >>> 32)).toNat = _
          rw [← hC0, ConLecheX86.Prove.Walk.hi_putW4]
          exact hkv
        have hf2 : ([C0, kw.getD 1 0#64, C2, C3].getD 2 0#64).toNat = x.a.key.ds.length := by
          show C2.toNat = _
          rw [← hC2]
          have h := hkd
          simp only [lo32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero] at h ⊢
          lia
        have hf3 : (lo32 [C0, kw.getD 1 0#64, C2, C3] 3).toNat = x.a.hi := by
          show (BitVec.setWidth 32 C3).toNat = _
          rw [← hC3, ConLecheX86.Prove.Walk.lo_putW4, ConLecheX86.Prove.Walk.lo_putW0, hw2]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        have hf4 : (hi32 [C0, kw.getD 1 0#64, C2, C3] 3).toNat = bs'.length := by
          show (BitVec.setWidth 32 (C3 >>> 32)).toNat = _
          rw [← hC3, ConLecheX86.Prove.Walk.hi_putW4]
          simp only [BitVec.toNat_setWidth]
          lia
        have hhole : (s.regs.r12.toBitVec ↦₆₄ᵣ* [C0, kw.getD 1 0#64, C2, C3]) ∗ HsRO (kw.getD 1 0#64) x.a.key.ds ⊢
            HoleNRO s.regs.r12.toBitVec
              { key := ⟨x.a.grp[i].1, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs'.length } := by
          unfold HoleNRO
          refine entails_trans ?_ (sepExists_intro [C0, kw.getD 1 0#64, C2, C3])
          exact pure_intro ⟨⟨rfl, hf0, hf1, hf2, RdOK.of_wr hWr⟩, hf3, hf4⟩
        have h1 := sat_freeze80' (lends_cells80 s.regs.r12.toBitVec C0 (kw.getD 1 0#64) C2 C3)
          (SepProp.Satisfies.mono (show _ ⊢ ((s.regs.r12.toBitVec ↦₆₄ C0) ∗
            ((s.regs.r12.toBitVec + 8#64) ↦₆₄ kw.getD 1 0#64) ∗ ((s.regs.r12.toBitVec + 16#64) ↦₆₄ C2) ∗
            ((s.regs.r12.toBitVec + 24#64) ↦₆₄ C3)) ∗ _ by xent) hm)
        have h2 := SepProp.Satisfies.mono (sepConj_mono_left (cells_wordsRO80 _ C0 (kw.getD 1 0#64) C2 C3)) h1
        clear h1 hm
        have h2b := SepProp.Satisfies.mono
          (sepConj_mono_left (dupRO (roPlain_HsRO (kw.getD 1 0#64) x.a.key.ds)))
          (SepProp.Satisfies.mono (show _ ⊢ HsRO (kw.getD 1 0#64) x.a.key.ds ∗ _ by xent) h2)
        clear h2
        have h3 := SepProp.Satisfies.mono (sepConj_mono_left hhole)
          (SepProp.Satisfies.mono (show _ ⊢ ((s.regs.r12.toBitVec ↦₆₄ᵣ* [C0, kw.getD 1 0#64, C2, C3]) ∗
            HsRO (kw.getD 1 0#64) x.a.key.ds) ∗ _ by xent) h2b)
        clear h2b
        have hps := partSeg_snoc80 (P2 := w.getD 5 0#64) (H := s.regs.r12.toBitVec) (prog := x.a.prog)
          (nhs := nhs) (hole := ⟨⟨x.a.grp[i].1, x.a.key.lvls, x.a.key.ds⟩, x.a.hi, bs'.length⟩)
          (g := x.a.grp.length) (n := 32 * (x.a.grp.length - i) - 32)
          (by rw [hnl]; exact hr12) (by rw [hnl]; lia) hRP2
        have h4 := SepProp.Satisfies.mono (sepConj_mono_left hps)
          (SepProp.Satisfies.mono (show _ ⊢ (((w.getD 5 0#64) ↦₆₄ᵣ
              BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length)) ∗
            HolesNRO (w.getD 5 0#64 + 8#64) (x.a.prog ++ nhs) ∗
            HoleNRO s.regs.r12.toBitVec
              { key := ⟨x.a.grp[i].1, x.a.key.lvls, x.a.key.ds⟩, base := x.a.hi, nIdx := bs'.length } ∗
            memRegion (s.regs.r12.toBitVec + 32#64) (32 * (x.a.grp.length - i) - 32)) ∗ _ by xent) h3)
        clear h3
        try simp only [h13] at h4
        rw [hw7] at h4
        have h5 := SepProp.Satisfies.mono (sepConj_mono_left (grpRO_close ⟨hgl, hge, hgr, hgsz⟩))
          (SepProp.Satisfies.mono (show _ ⊢ ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗
              ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗ _ by
            rw [WordList.wordsRO_cell (x.a.G + 8#64) gw i (by lia)]
            xent) h4)
        clear h4
        have h6 := SepProp.Satisfies.mono
          (sepConj_mono_left (keyPRO_close80 (A := x.a.K) (k := x.a.key) (nPc := x.a.nPc)
            ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩))
          (SepProp.Satisfies.mono (show _ ⊢ ((x.a.K ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) x.a.key.ds) ∗ _ by
            xent) h5)
        clear h5
        have hsegt : (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat ≤
            rtj.toNat := by
          have := (w.getD 5 0#64).isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (a := 8 + 32 * (x.a.prog.length + x.a.grp.length)) (by lia),
            Nat.mod_eq_of_lt (by lia)]
          lia
        have h7 := SepProp.Satisfies.mono (sepConj_mono_left
            (span_grow80 (vs := G0.cells32 bs') hsegt (by
              have := hgrow.nowrap; have := x.rl.isLt
              simp only [G0.cells32, List.length_map]
              lia) (by
              simp only [G0.cells32, List.length_map]
              exact htop')))
          (SepProp.Satisfies.mono (show _ ⊢ (RoomBytes
              (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
              (rtj.toNat - (w.getD 5 0#64 +
                BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
            (IbList rtj (G0.cells32 bs') ∗
              memRegion (rtj + BitVec.ofNat 64 (4 * (G0.cells32 bs').length))
                (round8 (4 * (G0.cells32 bs').length) - 4 * (G0.cells32 bs').length))) ∗ _ by
            simp only [G0.cells32, List.length_map]
            xent) h6)
        clear h6
        simp only [G0.cells32, List.length_map] at h7
        rw [hW5, KCells_eqFr, hw7]
        simp only [FrameF, XC]
        xsep h7
      all_goals (try simp only [Cut.meas]); lia
  ·
    rename_i hb8
    have hbC := code_ctors80 hk
    refine X86WP.Loop.exit_goto_at hbC (X86WP.Loop.label_head hbC rfl) rfl ?_
    have hid := fun (_ : Unit) => (⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc,
      hext, hφ, hext_pk, hrt, hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2,
      henv, hcom0, hS, hB, hal16, hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive,
      hwf, hgnm, hnm, hsl, h240, hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hbC⟩
      : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hile hnl hmod
      hw8 hw7 h12 hw0 hw1 hw2 hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx
      hracc hnsacc hnsroom hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp
      hlo2 hb8 hbC
    xstep 3
    all_goals (refine match hid () with
      | ⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt,
        hroom, hile, hnl, hmod, hw8, hw7, h12, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB,
        hal16, hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm,
        hsl, h240, hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8,
        hbC⟩ => ?_; clear hid)
    have hig : i = x.a.grp.length := by
      have h := congrArg BitVec.toNat hb8
      rw [hw8, BitVec.toNat_zero] at h
      lia
    subst hig
    intro mm hmm
    have hmm1 := SepProp.Satisfies.mono
      (sepConj_mono_right (sepConj_mono_left (grpRO_close ⟨hgl, hge, hgr, hgsz⟩))) hmm
    clear hmm
    obtain ⟨F0, hF0, hmm2⟩ := sat_hide80
      (A := (s.regs.rbp.toBitVec ↦₆₄* w) ∗ KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗
        IbRoom x.S x.rb rtj x.rl ∗ GrpRO x.a.G x.a.grp ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))
      hmm1 (by xent)
    clear hmm1
    refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) mm hmm2
    clear hmm2
    xcallIE80 hgc with (⟨x.S, x.B, x.fe, xj, σj, φj, x.lo, x.lim, x.rb, rtj, x.rl,
      ⟨x.a.nPc, x.a.G, x.a.grp, EL.img x.x.env⟩⟩ : IArgs T GC) (frame := F1)
    case hmem => simp only [IAt, gcSig]; xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ?_, fun p hp => IsNameN.ext hext (hnm p hp)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (kw.getD 2 0#64 >>> 32))).toNat = x.a.nPc
        have h := hkn
        simp only [hi32, BitVec.toNat_setWidth] at h ⊢
        lia
      · show w.getD 3 0#64 = x.a.G
        exact hw3
      · show x.a.grp.length < 2 ^ 61
        lia
    case hxargs =>
      show EL.img xj.env = EL.img x.x.env
      exact congrArg EL.img henv
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφtop
    case hlo => exact hslack
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hkacc
    case hracc => exact roomAcc_mono80 hracc hrt hroom.le2
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 240) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 240 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hends hm'
      subst hF0
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ?_, ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h14
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h15
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
    case hret =>
      intro s1 v σ' x' φ' rt' hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp
      have hm1' : @nestGroupCtors RState T.I x.fe x.a.nPc (x.a.grp.map (fun p : Handle × Handle => p.1)) [] σj =
          .ok (v, σ') := hm1
      have hv32 : 24 * v.length + 8 < 2 ^ 64 := hres1.1
      have hcty : ∀ cc ∈ v, LiveE σ'.store cc.1.type := hres1.2
      have henv' : x'.env = x.x.env := hxp.trans henv
      intro mm hmm
      simp only [IAt, gcSig, ConLecheX86.F2.Prove.F11.Nest.CtsOut, ConLecheX86.Prove.F11.Nest.CtsOut, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmm
      try simp only [sepExists_sepConj, sepConj_sepExists] at hmm
      try rw [← lpsEnv_f2_rec] at hmm
      obtain ⟨cw, hmm⟩ := sat_sepExists hmm
      obtain ⟨hcw, hmm⟩ := sat_pure (SepProp.Satisfies.mono (show _ ⊢ ⌜CsRep v cw ∧
        (∀ j (hj : j < v.length), LpsEnv (EL.img x.x.env) (cw.getD (3 * j + 2) 0#64) (v[j]).1.lps) ∧
        rtj.toNat ≤ s1.regs.rax.toBitVec.toNat ∧
        s1.regs.rax.toBitVec.toNat + 8 + 8 * cw.length ≤ rt'.toNat⌝ ∗ _ by xent) hmm)
      obtain ⟨gw2, hgw2, hmm⟩ := sat_grpRO (SepProp.Satisfies.mono
        (show _ ⊢ GrpRO x.a.G x.a.grp ∗ _ by xent) hmm)
      rw [← hw3] at hmm
      have hGzero : (w.getD 3 0#64 - w.getD 3 0#64).toNat = 0 := by rw [BitVec.sub_self]; rfl
      have hRG : RdOK (w.getD 3 0#64) 8 := by
        have h := hgw2.2.2.1
        rw [← hw3] at h
        exact h.within (by lia)
      refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) mm hmm
      clear hmm
      simp only [afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have hid := fun (_ : Unit) => (⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo,
        hkacc, hext, hφ, hext_pk, hrt, hroom, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16,
        hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm, hsl, h240,
        hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hbC, hile, hnl, hmod, hw8,
        hw7, h12, hF0, hm1, hres1, hrep1, hgeo1, hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1, hxp, hm1', hv32, hcty,
        henv', hcw, hmm, hgw2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hw0 hw1 hw2
        hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx hracc hnsacc hnsroom
        hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp hlo2 hb8 hbC hile hnl
        hmod hw8 hw7 h12 hF0 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp hm1' hv32 hcty henv' hcw
        hmm hgw2
      xstep 2
      all_goals (refine match hid () with
        | ⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt,
          hroom, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16, hneed, harea, hlimrsp,
          hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm, hsl, h240, hsr, hsw, hkn, hkc,
          hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hbC, hile, hnl, hmod, hw8, hw7, h12, hF0, hm1,
          hres1, hrep1, hgeo1, hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1, hxp, hm1', hv32, hcty, henv', hcw, hmm,
          hgw2⟩ => ?_; clear hid)
      rw [ConLecheX86.Prove.F11.Nest.getD_set_ne w 6 3 s1.regs.rax.toBitVec (by decide)]
      have hid := fun (_ : Unit) => (⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo,
        hkacc, hext, hφ, hext_pk, hrt, hroom, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16,
        hneed, harea, hlimrsp, hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm, hsl, h240,
        hsr, hsw, hkn, hkc, hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hbC, hile, hnl, hmod, hw8,
        hw7, h12, hF0, hm1, hres1, hrep1, hgeo1, hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1, hxp, hm1', hv32, hcty,
        henv', hcw, hmm, hgw2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hw0 hw1 hw2
        hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx hracc hnsacc hnsroom
        hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp hlo2 hb8 hbC hile hnl
        hmod hw8 hw7 h12 hF0 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp hm1' hv32 hcty henv' hcw
        hmm hgw2
      xstep 2
      all_goals (refine match hid () with
        | ⟨hc, hal, hpb, hgc, hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hrep, hgeo, hkacc, hext, hφ, hext_pk, hrt,
          hroom, hw0, hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hS, hB, hal16, hneed, harea, hlimrsp,
          hslack, hφtop, hkaccx, hracc, hnsacc, hnsroom, hhi, hlive, hwf, hgnm, hnm, hsl, h240, hsr, hsw, hkn, hkc,
          hkv, hkd, hkr, hgl, hge, hgr, hgsz, htl, hrsp, hlo2, hb8, hbC, hile, hnl, hmod, hw8, hw7, h12, hF0, hm1,
          hres1, hrep1, hgeo1, hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1, hxp, hm1', hv32, hcty, henv', hcw, hmm,
          hgw2⟩ => ?_; clear hid)
      have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
      have hcnt : (BitVec.ofNat 64 x.a.grp.length <<< (2 : Nat)).toNat = 4 * x.a.grp.length := by
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_succ,
          Nat.pow_zero, Nat.one_mul]
        have := hsz
        lia
      have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
        have h1 := harea.below (n := 240) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 240 = s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
      subst hF0
      xcallRe hal with (⟨x.rb, rt', x.rl⟩ : AllocArgs)
      case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
      case hroom => lia
      case hD => have := s.regs.rsp.toBitVec.isLt; lia
      case hmem =>
        simp only [Reg64s.get64, ibAllocC, callEntry, MachineData.noMem, Reg64s.set64]
        rw [hlo2, h14S]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hargs => exact hroom1
      case hacc =>
        show IbRoomAcc _ _ _
        simp only [Reg64s.get64, callEntry, MachineData.noMem, Reg64s.set64]
        rw [h14S]
        exact roomAcc_mono80 hracc (by lia) hroom1.le2
      case hstk =>
        exact (StackArea.guard (slack := 0) harea8 (by have := harea8.1; lia) :
          StackAt 0 (s.regs.rsp.toBitVec - 8#64))
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ?_,
          ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
        · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h14
        · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h15
        · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
      case hret =>
        intro s2 hres2
        have hrax2 : s2.regs.rax.toBitVec = rt' := hres2.1
        refine I.wpS_sat_pure' (by
          conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hal1 => ?_)
        simp only [Reg64s.get64, I.ce_r14, I.ce_rdi, MachineData.noMem, hcnt] at hal1 ⊢
        have hgeo1' : IGeom T xj x' := hgeo1
        have hphi1' : φ' ≤ φj := hφ1
        have hrt1' : rtj.toNat ≤ rt'.toNat := hrt1
        have hroom1' : IbRoomOK x.rb rt' x.rl := hroom1
        have hrax2n : s2.regs.rax.toBitVec.toNat = rt'.toNat := by rw [hrax2]
        have h8 : (x.rl.toNat - rt'.toNat) % 8 = 0 := by
          have h1 := hroom1'.al_top
          have h2 := hroom1'.al_lim
          have h3 := hroom1'.le2
          lia
        have hroomA := I.roomOK_alloc' (n := round8 (4 * x.a.grp.length)) hroom1'
          (round8_le80 hal1.1 h8) (round8_mod80 _)
        rw [← hrax2] at hroomA
        rw [← hrax2]
        have hid := fun (_ : Unit) => (⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hgeo, hext, hφ, hext_pk, hrt, hw0,
          hw1, hw2, hw3, hw4, hsz, hP2top, hP2, henv, hcom0, hal16, hneed, hslack, hracc, hhi, hsl, h240, hkn, hkc,
          hkv, hkd, hkr, htl, hrsp, hlo2, hile, hnl, hmod, hrep1, hacc1, hext1, hext1_pk, hm1', hv32, hcty, henv',
          hcw, hgw2, h14S, hrax2, hgeo1', hphi1', hrt1', hroom1', hrax2n, hroomA⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        clear hc hal hpb hgc hsp hdf hkept h14 h15 hbx hbp h13 hrep hgeo hkacc hext hφ hext_pk hrt hroom hw0 hw1 hw2
          hw3 hw4 hsz hP2top hP2 henv hcom0 hS hB hal16 hneed harea hlimrsp hslack hφtop hkaccx hracc hnsacc hnsroom
          hhi hlive hwf hgnm hnm hsl h240 hsr hsw hkn hkc hkv hkd hkr hgl hge hgr hgsz htl hrsp hlo2 hb8 hbC hile
          hnl hmod hw8 hw7 h12 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp hm1' hv32 hcty henv'
          hcw hgw2 hGzero hRG h14S hcnt harea8 hmm hres2 hrax2 hal1 hgeo1' hphi1' hrt1' hroom1' hrax2n h8 hroomA
        xrun hk
        all_goals (refine match hid () with
          | ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h13, hgeo, hext, hφ, hext_pk, hrt, hw0, hw1, hw2, hw3, hw4, hsz,
            hP2top, hP2, henv, hcom0, hal16, hneed, hslack, hracc, hhi, hsl, h240, hkn, hkc, hkv, hkd, hkr, htl,
            hrsp, hlo2, hile, hnl, hmod, hrep1, hacc1, hext1, hext1_pk, hm1', hv32, hcty, henv', hcw, hgw2, h14S,
            hrax2, hgeo1', hphi1', hrt1', hroom1', hrax2n, hroomA⟩ => ?_; clear hid)
        have eslot : ∀ (j : Nat), j < 6 →
            (((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).set 8
              (x.a.G + 8#64)).getD j 0#64 = w.getD j 0#64 := by
          intro j hj
          rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 j _ (by lia), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 7 j _ (by lia),
            ConLecheX86.Prove.F11.Nest.getD_set_ne _ 6 j _ (by lia)]
        have eW6 : (((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).set 8
            (x.a.G + 8#64)).getD 6 0#64 = s1.regs.rax.toBitVec := by
          rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 6 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 7 6 _ (by decide),
            ConLecheX86.Prove.F11.Nest.getD_set_eq _ 6 _ (by lia)]
        have eW7 : (((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).set 8
            (x.a.G + 8#64)).getD 7 0#64 = s2.regs.rax.toBitVec := by
          rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 7 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_eq _ 7 _ (by rw [length_set]; lia)]
        have eW8 : (((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).set 8
            (x.a.G + 8#64)).getD 8 0#64 = x.a.G + 8#64 := by
          rw [ConLecheX86.Prove.F11.Nest.getD_set_eq _ 8 _ (by rw [length_set, length_set]; lia)]
        have e3 : ((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).getD 3 0#64 = x.a.G := by
          rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 7 3 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 6 3 _ (by decide), hw3]
        rw [e3]
        xcut (.holes 0 σ' x' φ' (s2.regs.rax.toBitVec + BitVec.ofNat 64 (round8 (4 * x.a.grp.length)))
          (((w.set 6 s1.regs.rax.toBitVec).set 7 s2.regs.rax.toBitVec).set 8 (x.a.G + 8#64)) [] nhs v)
        case pre =>
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcom0, ?_,
            ⟨by exact hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans (T := T) hgeo hgeo1', by exact hacc1, by exact hext.trans hext1,
              Nat.le_trans hphi1' hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, ?_, hroomA.1⟩,
            Nat.zero_le _, rfl, ?_, hnl, holesModel_zero80 T hmod hm1', ?_, ?_, ?_, ?_, ?_, ?_, hsz, ?_, ?_, ?_,
            ?_, ?_, holes_facts_nil hcty henv'⟩
          · exact hsp
          · first | rfl | exact hdf | trivial
          · exact hkept
          · exact h14
          · exact h15
          · exact hbx
          · exact hbp
          · exact h13
          · simp only [List.length_set, hwl]
          · rw [hroomA.2, hrax2n]; lia
          · first | rfl | trivial
          · rw [eW8]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · rw [eslot 0 (by decide)]; exact hw0
          · rw [eslot 1 (by decide)]; exact hw1
          · rw [eslot 2 (by decide)]; exact hw2
          · rw [eslot 3 (by decide)]; exact hw3
          · rw [eslot 4 (by decide)]; exact hw4
          · rw [eslot 5 (by decide), hroomA.2]; lia
          · rw [eW7, hrax2n]; lia
          · rw [eW7, hroomA.2, hrax2n]; lia
          · rw [eslot 5 (by decide)]; exact hP2
          · rw [eslot 5 (by decide), eW7, hrax2n]; lia
        case mem =>
          have hRdCts : RdOK s1.regs.rax.toBitVec 8 := by
            refine RdOK.of_wr (hracc.2.2.2.within ?_)
            have := hroom1'.le2
            have := x.rt.isLt
            have := hcw.2.2.1
            have := hcw.2.2.2
            rw [BitVec.toNat_sub]
            lia
          have hRdCs : RdOK (s1.regs.rax.toBitVec + 8#64) (8 * cw.length) := by
            refine RdOK.of_wr (hracc.2.2.2.within ?_)
            have := hroom1'.le2
            have := x.rt.isLt
            have := hcw.2.2.1
            have := hcw.2.2.2
            have := s1.regs.rax.toBitVec.isLt
            rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
          rw [hlo2, h14S, X86WP.Heap.pointsToWords64_cons] at hm
          have h1 := sat_freeze80' (Lends.sepConj (Lends.pointsTo64 s1.regs.rax.toBitVec
              (BitVec.ofNat 64 v.length)) (Lends.pointsToWords64 (s1.regs.rax.toBitVec + 8#64) cw))
            (SepProp.Satisfies.mono (show _ ⊢ ((s1.regs.rax.toBitVec ↦₆₄ BitVec.ofNat 64 v.length) ∗
              ((s1.regs.rax.toBitVec + 8#64) ↦₆₄* cw)) ∗ _ by xent) hm)
          have h1b := SepProp.Satisfies.mono (sepConj_mono_left
            (dupRO (P := (s1.regs.rax.toBitVec ↦₆₄ᵣ BitVec.ofNat 64 v.length) ∗
                ((s1.regs.rax.toBitVec + 8#64) ↦₆₄ᵣ* cw))
              ((ROPlain.pointsTo64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _)))) h1
          clear h1
          have h2 := SepProp.Satisfies.mono (sepConj_mono_left
              (ctsROL_of_ro80 hcw.1 hcw.2.1 hv32 (by lia) hRdCts hRdCs))
            (SepProp.Satisfies.mono (show _ ⊢ ((s1.regs.rax.toBitVec ↦₆₄ᵣ BitVec.ofNat 64 v.length) ∗
              ((s1.regs.rax.toBitVec + 8#64) ↦₆₄ᵣ* cw)) ∗ _ by xent) h1b)
          clear h1b
          have h3 := SepProp.Satisfies.mono (sepConj_mono_left (partSeg_full80 hnl (by lia)))
            (SepProp.Satisfies.mono (show _ ⊢ PartSeg (w.getD 5 0#64) x.a.prog nhs x.a.grp.length ∗ _ by
              xent) h2)
          clear h2
          have h4 := SepProp.Satisfies.mono (sepConj_mono_left
              (holesOut_nil80 s2.regs.rax.toBitVec x.a.grp.length))
            (SepProp.Satisfies.mono (show _ ⊢ memRegion s2.regs.rax.toBitVec
              (round8 (4 * x.a.grp.length)) ∗ _ by xent) h3)
          clear h3
          try simp only [h13] at h4
          rw [hw3] at h4
          have h5 := SepProp.Satisfies.mono (sepConj_mono_left (grpRO_close hgw2))
            (SepProp.Satisfies.mono (show _ ⊢ ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗
              ((x.a.G + 8#64) ↦₆₄ᵣ* gw2)) ∗ _ by xent) h4)
          clear h4
          have h6 := SepProp.Satisfies.mono
            (sepConj_mono_left (keyPRO_close80 (A := x.a.K) (k := x.a.key) (nPc := x.a.nPc)
              ⟨⟨hkl, hkc, hkv, hkd, hkr⟩, hkn⟩))
            (SepProp.Satisfies.mono (show _ ⊢ ((x.a.K ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) x.a.key.ds) ∗ _ by
              xent) h5)
          clear h5
          have hsegt : (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat ≤
              rtj.toNat := by
            have := (w.getD 5 0#64).isLt
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (a := 8 + 32 * (x.a.prog.length + x.a.grp.length)) (by lia),
              Nat.mod_eq_of_lt (by lia)]
            lia
          have h7 := SepProp.Satisfies.mono (sepConj_mono_left
              (span_cts80 (n := v.length) (u := s2.regs.rax.toBitVec) hsegt hcw.2.2.1
                (by rw [hrax2n]; exact hcw.2.2.2) (by
                have := rt'.isLt
                have := hcw.2.2.2
                lia)))
            (SepProp.Satisfies.mono (show _ ⊢ (RoomBytes
                (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
                (rtj.toNat - (w.getD 5 0#64 +
                  BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
              (memRegion rtj (s1.regs.rax.toBitVec.toNat - rtj.toNat) ∗
                (((s1.regs.rax.toBitVec ↦₆₄ᵣ BitVec.ofNat 64 v.length) ∗
                  ((s1.regs.rax.toBitVec + 8#64) ↦₆₄ᵣ* cw)) ∗
                  memRegion (s1.regs.rax.toBitVec + BitVec.ofNat 64 (8 + 8 * cw.length))
                    (s2.regs.rax.toBitVec.toNat -
                      (s1.regs.rax.toBitVec.toNat + 8 + 8 * cw.length))))) ∗ _ by xent) h6)
          clear h6
          rw [eslot 5 (by decide), eW6, eW7,
            roomBytes_empty (s2.regs.rax.toBitVec + BitVec.ofNat 64 (round8 (4 * x.a.grp.length)))]
          simp only [FrameF, XC, sepConj_emp, emp_sepConj]
          xsep h7
        all_goals (try simp only [Cut.meas]); lia

end Regions80

end ConLecheX86.F2.Prove.F11.Nest.Frame
