import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.Prove.F11.RoomRegainRO
import X86WP.Heap.Store
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM)

variable (T : TierI) [XHost]

omit [XHost] in
/-- A pure factor as an existential over its own proof. -/
theorem pure_as_exists (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = ∃∗ _ : φ, Q := by
  refine SepProp.ext (funext fun h => ?_)
  rw [pure_sepConj]
  exact propext ⟨fun hh => ⟨hh.1, hh.2⟩, fun hh => ⟨hh.1, hh.2⟩⟩

/-- **Opening an existential of the memory assertion** of a `wpS` goal. -/
theorem wpS_openE {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ a, wpS p Q E s (SepProp.Satisfies (P a))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ a, P a)) := by
  refine wpS_conseq (M' := fun m => ∃ a, SepProp.Satisfies (P a) m) (fun m hm => ?_) (wpS_exists h)
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := hm
  exact ⟨a, hh, ha, hk⟩

omit [XHost] in
/-- A memory that satisfies `P a` satisfies the existential. -/
theorem sat_exists {α : Sort _} {P : α → SepProp} {m : Mem 64} (a : α) (h : m ⊨ P a) : m ⊨ ∃∗ b, P b :=
  Satisfies.mono (sepExists_intro a) h

omit [XHost] in
theorem sat_repl {P P' Q F : SepProp} {m : Mem 64} (hq : Q ⊢ P ∗ F) (hp : P ⊢ P') (h : m ⊨ Q) :
    m ⊨ P' ∗ F := Satisfies.mono (sepConj_mono_left hp) (Satisfies.mono hq h)

omit [XHost] in
theorem sat_replF {P Q R F : SepProp} {m : Mem 64} (hq : R ⊢ P ∗ F) (hf : Freezes P Q) (h : m ⊨ R) :
    m ⊨ Q ∗ F := sat_freeze hf (Satisfies.mono hq h)

omit [XHost] in
/-- No byte is a region of no bytes (the loop's last turn leaves `memRegion _ (32 * 0)`). -/
theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = SepProp.emp := by
  have hnone : ∀ (f : BitVec 64 → BitVec 8), regionHeap a 0 f = Heap.empty := by
    intro f
    refine Heap.ext (funext fun b => ?_) rfl
    have hout : ¬ InRegion a 0 b := Nat.not_lt_zero _
    show (if InRegion a 0 b then some (HeapCell.rw (f b)) else none) = none
    simp [hout]
  refine SepProp.ext (funext fun h => propext ⟨?_, ?_⟩)
  · rintro ⟨f, hf⟩
    show h = Heap.empty
    rw [show h = regionHeap a 0 f from hf, hnone]
  · intro hh
    refine ⟨fun _ => 0#8, ?_⟩
    show h = regionHeap a 0 _
    rw [hnone, show h = Heap.empty from hh]

/-! ## The cell the loop writes -/

/-- The 32 bytes of the cell the loop writes, split as the six stores write them (the addresses in the form
the stepper's normaliser leaves them). -/
theorem cell_split (D : BitVec 64) {n : Nat} (hb : 32 + n ≤ 2 ^ 64) :
    memRegion D (32 + n) = memRegion D 8 ∗ (memRegion (D + 8#64) 4 ∗ (memRegion (D + 12#64) 4 ∗
      (memRegion (D + 16#64) 8 ∗ (memRegion (D + 24#64) 4 ∗ (memRegion (D + 28#64) 4 ∗
        memRegion (D + 32#64) n))))) := by
  have e1 : D + BitVec.ofNat 64 8 = D + 8#64 := rfl
  have e2 : D + 8#64 + BitVec.ofNat 64 4 = D + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : D + 12#64 + BitVec.ofNat 64 4 = D + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : D + 16#64 + BitVec.ofNat 64 8 = D + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : D + 24#64 + BitVec.ofNat 64 4 = D + 28#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : D + 28#64 + BitVec.ofNat 64 4 = D + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [msplit D (i := 8) (j := 24 + n) (n := 32 + n) (by lia) (by lia), e1,
    msplit (D + 8#64) (i := 4) (j := 20 + n) (n := 24 + n) (by lia) (by lia), e2,
    msplit (D + 12#64) (i := 4) (j := 16 + n) (n := 20 + n) (by lia) (by lia), e3,
    msplit (D + 16#64) (i := 8) (j := 8 + n) (n := 16 + n) (by lia) (by lia), e4,
    msplit (D + 24#64) (i := 4) (j := 4 + n) (n := 8 + n) (by lia) (by lia), e5,
    msplit (D + 28#64) (i := 4) (j := n) (n := 4 + n) (by lia) (by lia), e6]

omit [XHost] in
/-- Two adjacent 32-bit cells are one 64-bit cell (the low half first). -/
theorem pair32 (a : BitVec 64) (u v : BitVec 32) :
    ((a ↦₃₂ u) ∗ ((a + 4#64) ↦₃₂ v)) = (a ↦₆₄ (v ++ u)) := by
  rw [pointsTo64_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

omit [XHost] in
/-- `pair32` as an entailment, for `sat_repl`. -/
theorem pair32E (a : BitVec 64) (u v : BitVec 32) :
    ((a ↦₃₂ u) ∗ ((a + 4#64) ↦₃₂ v)) ⊢ (a ↦₆₄ (v ++ u)) := by
  rw [pair32]
  exact entails_refl _

/-- **The cell the loop has just written, read-only**: the `KC_NEXT` word and the three KEY words (the first
and the third each written as two halves) are one cell of the chain. -/
theorem kcell_intro (D e : BitVec 64) (k : NestKey) (u0 u1 u2 : BitVec 64)
    (h0 : D ≠ 0#64) (h1 : RdOK D 32) (h2 : RdOK (D + 8#64) 24)
    (hc : (BitVec.setWidth 32 u0).toNat = k.cname)
    (hl : (BitVec.setWidth 32 (u0 >>> 32)).toNat = k.lvls)
    (hn : (BitVec.setWidth 32 u2).toNat = k.ds.length) :
    ((D ↦₆₄ᵣ e) ∗ (((D + 8#64) ↦₆₄ᵣ u0) ∗ (((D + 16#64) ↦₆₄ᵣ u1) ∗
      (((D + 24#64) ↦₆₄ᵣ u2) ∗ HsRO u1 k.ds)))) ⊢ KCell D k e := by
  rw [KCell]
  refine entails_trans (pure_intro ⟨h0, h1⟩) (sepConj_mono_right (sepConj_mono_right ?_))
  rw [KeyRO]
  refine entails_trans ?_ (sepExists_intro [u0, u1, u2])
  refine entails_trans (pure_intro ⟨rfl, hc, hl, hn, h2⟩) (sepConj_mono_right ?_)
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_nil, show D + 8#64 + 8#64 = D + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show D + 16#64 + 8#64 = D + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [sepConj_emp, sepConj_assoc]
  exact entails_refl _

/-! ## The room's span through the loop -/

omit [XHost] in
/-- **Four read-only words are 32 bytes of the room.** -/
theorem room32_of_ro (D a b c d : BitVec 64) :
    ((D ↦₆₄ᵣ a) ∗ (((D + 8#64) ↦₆₄ᵣ b) ∗ (((D + 16#64) ↦₆₄ᵣ c) ∗ ((D + 24#64) ↦₆₄ᵣ d)))) ⊢ RoomBytes D 32 := by
  have e1 : D + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = D + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : D + 16#64 + BitVec.ofNat 64 8 = D + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, roomBytes_split D 8 _ (by lia),
    roomBytes_split (D + BitVec.ofNat 64 8) 8 _ (by lia),
    roomBytes_split (D + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by lia), e1, e2]
  exact sepConj_mono (roomBytes_of_word64RO _ _) (sepConj_mono (roomBytes_of_word64RO _ _)
    (sepConj_mono (roomBytes_of_word64RO _ _) (roomBytes_of_word64RO _ _)))

/-- **A frozen KEY cell and its 32 room bytes**: the four words are read-only, so they are held twice (`dupRO`),
once in the cell and once as the room's bytes. -/
theorem kcell_room (D e : BitVec 64) (k : NestKey) (u0 u1 u2 : BitVec 64)
    (h0 : D ≠ 0#64) (h1 : RdOK D 32) (h2 : RdOK (D + 8#64) 24)
    (hc : (BitVec.setWidth 32 u0).toNat = k.cname)
    (hl : (BitVec.setWidth 32 (u0 >>> 32)).toNat = k.lvls)
    (hn : (BitVec.setWidth 32 u2).toNat = k.ds.length) :
    ((D ↦₆₄ᵣ e) ∗ (((D + 8#64) ↦₆₄ᵣ u0) ∗ (((D + 16#64) ↦₆₄ᵣ u1) ∗
      (((D + 24#64) ↦₆₄ᵣ u2) ∗ HsRO u1 k.ds)))) ⊢ KCell D k e ∗ RoomBytes D 32 := by
  have hW : ROPlain ((D ↦₆₄ᵣ e) ∗ (((D + 8#64) ↦₆₄ᵣ u0) ∗ (((D + 16#64) ↦₆₄ᵣ u1) ∗
      ((D + 24#64) ↦₆₄ᵣ u2)))) :=
    (ROPlain.pointsTo64RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
      ((ROPlain.pointsTo64RO _ _).sepConj (ROPlain.pointsTo64RO _ _)))
  refine entails_trans ?_
    (sepConj_mono (kcell_intro D e k u0 u1 u2 h0 h1 h2 hc hl hn) (room32_of_ro D e u0 u1 u2))
  refine entails_trans (Q := ((D ↦₆₄ᵣ e) ∗ (((D + 8#64) ↦₆₄ᵣ u0) ∗ (((D + 16#64) ↦₆₄ᵣ u1) ∗
      ((D + 24#64) ↦₆₄ᵣ u2)))) ∗ HsRO u1 k.ds) (by xent) ?_
  refine entails_trans (sepConj_mono_left (dupRO hW)) ?_
  xent

theorem cell_freezeR (D e : BitVec 64) (k : NestKey) (u0 u1 u2 : BitVec 64)
    (h0 : D ≠ 0#64) (h1 : RdOK D 32) (h2 : RdOK (D + 8#64) 24)
    (hc : (BitVec.setWidth 32 u0).toNat = k.cname)
    (hl : (BitVec.setWidth 32 (u0 >>> 32)).toNat = k.lvls)
    (hn : (BitVec.setWidth 32 u2).toNat = k.ds.length) :
    Freezes ((D ↦₆₄ e) ∗ (((D + 8#64) ↦₆₄ u0) ∗ (((D + 16#64) ↦₆₄ u1) ∗
        (((D + 24#64) ↦₆₄ u2) ∗ HsRO u1 k.ds)))) (KCell D k e ∗ RoomBytes D 32) :=
  Freezes.mono ((Freezes.pointsTo64 _ _).sepConj ((Freezes.pointsTo64 _ _).sepConj
    ((Freezes.pointsTo64 _ _).sepConj ((Freezes.pointsTo64 _ _).sepConj
      (Freezes.ro (roPlain_HsRO _ _))))))
    (kcell_room D e k u0 u1 u2 h0 h1 h2 hc hl hn)

omit [XHost] in
/-- **The span `[a, n)` followed by `l` bytes at `E = n` is `[a, n + l)`.** -/
theorem room_join_at {a E : BitVec 64} {n l : Nat} (hE : E.toNat = n) (ha : a.toNat ≤ n)
    (h64 : n + l ≤ 2 ^ 64) :
    RoomBytes a (n - a.toNat) ∗ RoomBytes E l ⊢ RoomBytes a (n + l - a.toNat) := by
  have e1 : n + l - a.toNat = (n - a.toNat) + l := by lia
  have e2 : a + BitVec.ofNat 64 (n - a.toNat) = E := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    have := E.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by lia : n - a.toNat < 2 ^ 64),
      show a.toNat + (n - a.toNat) = n by lia]
    exact Nat.mod_eq_of_lt (by lia)
  rw [e1, roomBytes_split a _ _ (by lia), e2]
  exact entails_refl _

set_option maxHeartbeats 4000000 in
theorem r_cell {k : Nat} (hk : XInfixAt newCode k) (nd : Nat) (x : IArgs T NKA) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Mid T) (j : Nat) :
    (cuts2 T nd x R ra t).Region ((ncnC T nd).Outcome 0 x R ra t) (.cell M j) := by
  xenter hk
  obtain ⟨hregs, hmid, hfix, hj0, hjn, hcx, hdx, hsi, hr8⟩ := hpre
  obtain ⟨hsp, hbp, hbx, h13, h12, h14, h15, hdf, hkept⟩ := hregs
  have hrt := M.rt1.isLt
  have hgl : 32 * M.grp.length < 2 ^ 64 := by have := hmid.alloc; lia
  have harb := hmid.arb
  have halloc := hmid.alloc
  have hle2 := hmid.room.le2
  have hwr : WrOK M.A (32 * M.grp.length) :=
    (hfix.racc.2.2.2).within (by
      have hsub : (M.A - x.rt).toNat = M.A.toNat - x.rt.toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia)
  have hdA : (s.regs.rdx.toBitVec - M.A).toNat = 32 * (M.grp.length - j) := by
    rw [hdx]; simp only [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
  have hwrD : WrOK s.regs.rdx.toBitVec 32 := hwr.within (by rw [hdA]; lia)
  have hsiG : M.G + 8#64 + BitVec.ofNat 64 (8 * (M.grp.length - j)) = s.regs.rsi.toBitVec := by
    rw [hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  simp only [CellMem, nkSig, ConLecheX86.Prove.F11.Nest.GrpRO, KeyPRO, pure_as_exists,
    sepExists_sepConj, sepConj_sepExists] at hmem ⊢
  rw [← hdx, show 32 * j = 32 + 32 * (j - 1) from by lia,
    cell_split s.regs.rdx.toBitVec (by lia), ← h13] at hmem ⊢
  clear hmem
  refine wpS_openE fun ws => ?_
  refine wpS_openE fun hgp => ?_
  refine wpS_openE fun kw => ?_
  refine wpS_openE fun hkp => ?_
  obtain ⟨hwsl, hwsE, hGrd, hGb⟩ := hgp
  obtain ⟨⟨hkwl, hkcn, hklv, hknd, hkrd⟩, hknpc⟩ := hkp
  obtain ⟨w0, w1, w2, rfl⟩ : ∃ a b c, kw = [a, b, c] := by
    match kw, hkwl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have hrdK : RdOK s.regs.r13.toBitVec 24 := hkrd
  have hrdSi : RdOK s.regs.rsi.toBitVec 4 := by
    refine hGrd.within ?_
    rw [hsi, bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  rw [WordList.wordsRO_cell (M.G + 8#64) ws (M.grp.length - j) (by lia), hsiG]
  have hig : M.grp.length - j < M.grp.length := by lia
  have hDnat : s.regs.rdx.toBitVec.toNat = M.A.toNat + 32 * (M.grp.length - j) := by
    rw [hdx, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := hmid.alloc
    have := M.A.isLt
    lia
  have hDnz : s.regs.rdx.toBitVec ≠ 0#64 := by
    intro h0
    have hnz := hmid.nz
    rw [h0, BitVec.toNat_ofNat] at hDnat
    lia
  have hRd32 : RdOK s.regs.rdx.toBitVec 32 := RdOK.of_wr hwrD
  have hRd24 : RdOK (s.regs.rdx.toBitVec + 8#64) 24 :=
    RdOK.within_wr hwrD (by rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  have hc : (BitVec.setWidth 32 (BitVec.setWidth 32 (w0 >>> 32) ++
      BitVec.setWidth 32 (ws.getD (M.grp.length - j) 0#64))).toNat = M.grp[M.grp.length - j].1 := by
    rw [BitVec.setWidth_append_eq_right]
    exact (hwsE (M.grp.length - j) hig).1
  have hl : (BitVec.setWidth 32 ((BitVec.setWidth 32 (w0 >>> 32) ++
      BitVec.setWidth 32 (ws.getD (M.grp.length - j) 0#64)) >>> 32)).toNat = x.a.key.lvls := by
    rw [BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.extractLsb'_append_eq_left]
    exact hklv
  have hn : (BitVec.setWidth 32 (BitVec.setWidth 32 (w2 >>> 32) ++
      BitVec.setWidth 32 (w2 >>> 0))).toNat = x.a.key.ds.length := by
    rw [BitVec.setWidth_append_eq_right]
    simp only [BitVec.ushiftRight_zero]
    exact hknd
  have hone : (1#64 : BitVec 64).toNat = 1 := by simp
  xrun hk
  ·
    rename_i hne _
    have hcx1 : s.regs.rcx.toBitVec ≠ 1#64 := by simpa using hne
    have hj1 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with hlt | hge
      · exact absurd (show s.regs.rcx.toBitVec = 1#64 from
          BitVec.eq_of_toNat_eq (by rw [hcx, hone]; lia)) hcx1
      · exact hge
    have haddr : s.regs.rdx.toBitVec + 32#64 =
        M.A + BitVec.ofNat 64 (32 * (M.grp.length - (j - 1))) := by
      rw [hdx, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 (32 * (M.grp.length - j))) 32#64, BitVec.ofNat_add_ofNat,
        show 32 + 32 * (M.grp.length - j) = 32 * (M.grp.length - (j - 1)) from by lia]
    have hactof : actOf T x (M.grp.take (M.grp.length - j)) ++
          [(⟨M.grp[M.grp.length - j].1, x.a.key.lvls, x.a.key.ds⟩ : NestKey)] =
        actOf T x (M.grp.take (M.grp.length - (j - 1))) := by
      rw [show M.grp.length - (j - 1) = M.grp.length - j + 1 from by lia, List.take_add_one,
        List.getElem?_eq_getElem hig]
      simp only [actOf, List.map_append, Option.toList_some, List.map_cons, List.map_nil]
    xcut (.cell M (j - 1))
    · refine ⟨⟨hsp, hbp, hbx, h13, h12, h14, h15, hdf, hkept⟩, hmid, hfix, by lia, by lia, ?_,
        haddr, ?_, hr8⟩
      ·
        have := s.regs.rcx.toBitVec.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia
      ·
        rw [hsi, BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 (8 + 8 * (M.grp.length - j))) 8#64, BitVec.ofNat_add_ofNat,
          show 8 + (8 + 8 * (M.grp.length - j)) = 8 + 8 * (M.grp.length - (j - 1)) from by lia]
    ·
      rw [show ([w0, w1, w2] : List (BitVec 64)).getD 0 0#64 = w0 from rfl,
        show ([w0, w1, w2] : List (BitVec 64)).getD 1 0#64 = w1 from rfl,
        show ([w0, w1, w2] : List (BitVec 64)).getD 2 0#64 = w2 from rfl,
        show s.regs.rdx.toBitVec + 12#64 = s.regs.rdx.toBitVec + 8#64 + 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rdx.toBitVec + 28#64 = s.regs.rdx.toBitVec + 24#64 + 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        ← hsiG] at hm
      have h2 := sat_repl (P := HsRO w1 x.a.key.ds) (by xent)
        (dupRO (roPlain_HsRO w1 x.a.key.ds)) hm
      have h3 := sat_repl (P := ((s.regs.rdx.toBitVec + 8#64) ↦₃₂
          BitVec.setWidth 32 (ws.getD (M.grp.length - j) 0#64)) ∗
        ((s.regs.rdx.toBitVec + 8#64 + 4#64) ↦₃₂ BitVec.setWidth 32 (w0 >>> 32))) (by xent)
        (pair32E _ _ _) h2
      have h4 := sat_repl (P := ((s.regs.rdx.toBitVec + 24#64) ↦₃₂ BitVec.setWidth 32 (w2 >>> 0)) ∗
        ((s.regs.rdx.toBitVec + 24#64 + 4#64) ↦₃₂ BitVec.setWidth 32 (w2 >>> 32))) (by xent)
        (pair32E _ _ _) h3
      have h5 := sat_replF (by xent) (cell_freezeR s.regs.rdx.toBitVec (s.regs.rdx.toBitVec + 32#64)
        ⟨M.grp[M.grp.length - j].1, x.a.key.lvls, x.a.key.ds⟩ _ w1 _ hDnz hRd32 hRd24 hc hl hn) h4
      have hgrpE : (((M.G + 8#64 + BitVec.ofNat 64 (8 * (M.grp.length - j))) ↦₆₄ᵣ
            ws.getD (M.grp.length - j) 0#64) ∗
          (((M.G + 8#64) ↦₆₄ᵣ* ws.take (M.grp.length - j)) ∗
            ((M.G + 8#64 + BitVec.ofNat 64 (8 * (M.grp.length - j)) + 8#64) ↦₆₄ᵣ*
              ws.drop (M.grp.length - j + 1)))) ⊢ ((M.G + 8#64) ↦₆₄ᵣ* ws) := by
        rw [← WordList.wordsRO_cell (M.G + 8#64) ws (M.grp.length - j) (by lia)]
        exact entails_refl _
      have h6 := sat_repl (by xent) hgrpE h5
      have h7 := sat_repl (P := RoomBytes x.rt (M.A.toNat + 32 * (M.grp.length - j) - x.rt.toNat) ∗
          RoomBytes s.regs.rdx.toBitVec 32) (by xent) (room_join_at hDnat (by lia) (by lia)) h6
      rw [show M.A.toNat + 32 * (M.grp.length - j) + 32 - x.rt.toNat =
        M.A.toNat + 32 * (M.grp.length - (j - 1)) - x.rt.toNat from by lia] at h7
      have h8 := sat_repl (P := KSeg M.A (actOf T x (M.grp.take (M.grp.length - j)))
          s.regs.rdx.toBitVec ∗
        KCell s.regs.rdx.toBitVec ⟨M.grp[M.grp.length - j].1, x.a.key.lvls, x.a.key.ds⟩
          (s.regs.rdx.toBitVec + 32#64)) (by xent) (KSeg.snoc _ _ _ _ _) h7
      rw [hactof, haddr] at h8
      rw [CellMem]
      simp only [nkSig, ConLecheX86.Prove.F11.Nest.GrpRO, KeyPRO, pure_as_exists,
        sepExists_sepConj, sepConj_sepExists]
      rw [← h13]
      refine sat_exists ws (sat_exists ⟨hwsl, hwsE, hGrd, hGb⟩ (sat_exists [w0, w1, w2]
        (sat_exists ⟨⟨hkwl, hkcn, hklv, hknd, hrdK⟩, hknpc⟩ ?_)))
      rw [show ([w0, w1, w2] : List (BitVec 64)).getD 1 0#64 = w1 from rfl]
      xsep h8
    · show 2 + (j - 1) < 2 + j
      lia
  ·
    rename_i he _
    have hj1 : j = 1 := by rw [← hcx, he]; simp
    subst hj1
    have hne' : M.grp.isEmpty = false := by
      cases hgrp : M.grp with
      | nil => exfalso; rw [hgrp, List.length_nil] at hjn; lia
      | cons a l => rfl
    have hhead : headOf T M = M.A := by rw [headOf, hne']; simp
    have hlen1 : M.grp.length - 1 + 1 = M.grp.length := by lia
    have hactofF : actOf T x (M.grp.take (M.grp.length - 1)) ++
          [(⟨M.grp[M.grp.length - 1].1, x.a.key.lvls, x.a.key.ds⟩ : NestKey)] = actOf T x M.grp := by
      have e1 : M.grp.take (M.grp.length - 1 + 1) =
          M.grp.take (M.grp.length - 1) ++ [M.grp[M.grp.length - 1]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hig]
        rfl
      calc actOf T x (M.grp.take (M.grp.length - 1)) ++
            [(⟨M.grp[M.grp.length - 1].1, x.a.key.lvls, x.a.key.ds⟩ : NestKey)]
          = actOf T x (M.grp.take (M.grp.length - 1) ++ [M.grp[M.grp.length - 1]]) := by
            simp only [actOf, List.map_append, List.map_cons, List.map_nil]
        _ = actOf T x (M.grp.take (M.grp.length - 1 + 1)) := by rw [e1]
        _ = actOf T x M.grp := by rw [hlen1, List.take_length]
    xcut (.frame M)
    · refine ⟨⟨hsp, hbp, hbx, h13, h12, h14, h15, hdf, hkept⟩, hmid, hfix, ?_⟩
      rw [hne']
      simpa using h12
    ·
      rw [show ([w0, w1, w2] : List (BitVec 64)).getD 0 0#64 = w0 from rfl,
        show ([w0, w1, w2] : List (BitVec 64)).getD 1 0#64 = w1 from rfl,
        show ([w0, w1, w2] : List (BitVec 64)).getD 2 0#64 = w2 from rfl,
        show s.regs.rdx.toBitVec + 12#64 = s.regs.rdx.toBitVec + 8#64 + 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rdx.toBitVec + 28#64 = s.regs.rdx.toBitVec + 24#64 + 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        hr8, ← hsiG, show 32 * (1 - 1) = 0 from rfl, memRegion_zero] at hm
      have h2 := sat_repl (P := HsRO w1 x.a.key.ds) (by xent)
        (dupRO (roPlain_HsRO w1 x.a.key.ds)) hm
      have h3 := sat_repl (P := ((s.regs.rdx.toBitVec + 8#64) ↦₃₂
          BitVec.setWidth 32 (ws.getD (M.grp.length - 1) 0#64)) ∗
        ((s.regs.rdx.toBitVec + 8#64 + 4#64) ↦₃₂ BitVec.setWidth 32 (w0 >>> 32))) (by xent)
        (pair32E _ _ _) h2
      have h4 := sat_repl (P := ((s.regs.rdx.toBitVec + 24#64) ↦₃₂ BitVec.setWidth 32 (w2 >>> 0)) ∗
        ((s.regs.rdx.toBitVec + 24#64 + 4#64) ↦₃₂ BitVec.setWidth 32 (w2 >>> 32))) (by xent)
        (pair32E _ _ _) h3
      have h5 := sat_replF (by xent) (cell_freezeR s.regs.rdx.toBitVec M.ah
        ⟨M.grp[M.grp.length - 1].1, x.a.key.lvls, x.a.key.ds⟩ _ w1 _ hDnz hRd32 hRd24 hc hl hn) h4
      have hgrpE : (((M.G + 8#64 + BitVec.ofNat 64 (8 * (M.grp.length - 1))) ↦₆₄ᵣ
            ws.getD (M.grp.length - 1) 0#64) ∗
          (((M.G + 8#64) ↦₆₄ᵣ* ws.take (M.grp.length - 1)) ∗
            ((M.G + 8#64 + BitVec.ofNat 64 (8 * (M.grp.length - 1)) + 8#64) ↦₆₄ᵣ*
              ws.drop (M.grp.length - 1 + 1)))) ⊢ ((M.G + 8#64) ↦₆₄ᵣ* ws) := by
        rw [← WordList.wordsRO_cell (M.G + 8#64) ws (M.grp.length - 1) (by lia)]
        exact entails_refl _
      have h6 := sat_repl (by xent) hgrpE h5
      have h7a := sat_repl (P := RoomBytes x.rt (M.A.toNat + 32 * (M.grp.length - 1) - x.rt.toNat) ∗
          RoomBytes s.regs.rdx.toBitVec 32) (by xent) (room_join_at hDnat (by lia) (by lia)) h6
      rw [show M.A.toNat + 32 * (M.grp.length - 1) + 32 = M.A.toNat + 32 * M.grp.length from by lia] at h7a
      have hEt : (M.A + BitVec.ofNat 64 (32 * M.grp.length)).toNat = M.A.toNat + 32 * M.grp.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 32 * M.grp.length < 2 ^ 64 by lia)]
        exact Nat.mod_eq_of_lt (show M.A.toNat + 32 * M.grp.length < 2 ^ 64 by lia)
      have h7 := sat_repl (P := RoomBytes x.rt (M.A.toNat + 32 * M.grp.length - x.rt.toNat) ∗
          RoomBytes (M.A + BitVec.ofNat 64 (32 * M.grp.length)) (M.rt1.toNat - (M.A.toNat + 32 * M.grp.length)))
        (by xent) (room_join_at hEt (by lia) (by lia)) h7a
      rw [show M.A.toNat + 32 * M.grp.length + (M.rt1.toNat - (M.A.toNat + 32 * M.grp.length)) - x.rt.toNat =
        M.rt1.toNat - x.rt.toNat from by lia] at h7
      have h8 := sat_repl (P := KSeg M.A (actOf T x (M.grp.take (M.grp.length - 1)))
          s.regs.rdx.toBitVec ∗
        KCell s.regs.rdx.toBitVec ⟨M.grp[M.grp.length - 1].1, x.a.key.lvls, x.a.key.ds⟩ M.ah)
        (by xent) (KSeg.snoc _ _ _ _ _) h7
      rw [hactofF] at h8
      have h8b := sat_repl (P := KChain M.ah x.a.ns.active) (by xent)
        (dupRO (roPlain_KChain M.ah x.a.ns.active)) h8
      have h9 := sat_repl (P := KSeg M.A (actOf T x M.grp) M.ah ∗ KChain M.ah x.a.ns.active) (by xent)
        (KSeg.full M.A M.ah (actOf T x M.grp) x.a.ns.active) h8b
      rw [FrameMem, hhead]
      simp only [nkSig, ConLecheX86.Prove.F11.Nest.GrpRO, KeyPRO, pure_as_exists,
        sepExists_sepConj, sepConj_sepExists]
      rw [← h13]
      refine sat_exists ws (sat_exists ⟨hwsl, hwsE, hGrd, hGb⟩ (sat_exists [w0, w1, w2]
        (sat_exists ⟨⟨hkwl, hkcn, hklv, hknd, hrdK⟩, hknpc⟩ ?_)))
      rw [show ([w0, w1, w2] : List (BitVec 64)).getD 1 0#64 = w1 from rfl]
      xsep h9

end ConLecheX86.F2.Prove.F11.Nest.ContNew
