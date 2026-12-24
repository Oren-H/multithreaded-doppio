import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.F9 (words32RO_splitB)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## Helpers -/

/-- A give-up leaves any heap. -/
theorem e80_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- A 64-bit register whose value is a u32 number, cut to 32 bits and widened back. -/
theorem e80_zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- A live expression handle is below `2^32`. -/
theorem e80_live32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.2

/-- `e80callK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "e80callK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| e80callK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

omit [XHost] in
/-- The 72 slot bytes of the frame as nine words. -/
theorem e80_region72 (a : BitVec 64) :
    memRegion a 72 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ (memRegion (a + 32#64) 8 ∗ (memRegion (a + 40#64) 8 ∗
        (memRegion (a + 48#64) 8 ∗ (memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 8))))))) := by
  have s1 := memRegion_split a 8 64 (by lia)
  have s2 := memRegion_split (a + 8#64) 8 56 (by lia)
  have s3 := memRegion_split (a + 16#64) 8 48 (by lia)
  have s4 := memRegion_split (a + 24#64) 8 40 (by lia)
  have s5 := memRegion_split (a + 32#64) 8 32 (by lia)
  have s6 := memRegion_split (a + 40#64) 8 24 (by lia)
  have s7 := memRegion_split (a + 48#64) 8 16 (by lia)
  have s8 := memRegion_split (a + 56#64) 8 8 (by lia)
  have a2 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : a + 40#64 + BitVec.ofNat 64 8 = a + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : a + 48#64 + BitVec.ofNat 64 8 = a + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a8 : a + 56#64 + BitVec.ofNat 64 8 = a + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6; rw [a7] at s7; rw [a8] at s8
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

omit [XHost] in
/-- A word list of nine words is the 72 slot bytes of the frame. -/
theorem e80_slot72 (t : MachineData) (fw : List (BitVec 64)) (h : fw.length = 9) :
    SlotW t fw ⊢ memRegion (t.regs.rsp.toBitVec - 104#64) 72 := by
  have hw := words64_region (t.regs.rsp.toBitVec - 104#64) fw (by rw [h]; decide)
  rw [h] at hw
  exact hw

/-- **The memory at the `occ` cut**, the NCTX and the PROG segment folded back from their cells. -/
theorem e80_occMem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (u : WAt T)
    (hrt : u.rt = x.rt)
    (fw : List (BitVec 64)) {NX PX : SepProp} (hN : NX ⊢ NctxFix x.a.C x.a.ctx x.a.nh)
    (hP : PX ⊢ ProgRO x.a.P x.a.prog) :
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B u.x ∗ KnotWords x.S x.lim u.φ false ∗ IbRoom x.S x.rb u.rt x.rl ∗
        (NX ∗ PX ∗ NsCells x.a.C x.a.ns) ∗ SlotW t fw ∗ SavedW t ∗ emp ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R) ⊢
      PosMem T x t ra R u fw emp (t.regs.rsp.toBitVec - 104#64) := by
  simp only [PosMem, PosRecs, hrt, Nat.sub_self, roomBytes_zero, emp_sepConj]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono hN (sepConj_mono_left hP))))))))

theorem e80_retMem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (ns' : NestState)
    (x' : ConLecheX86.F2.Prove.F7.KImg T.V) (φ' : Nat) (rt' : BitVec 64) (fw : List (BitVec 64))
    (hfw : fw.length = 9)
    {NX PX : SepProp} (hN : NX ⊢ NctxFix x.a.C x.a.ctx x.a.nh) (hP : PX ⊢ ProgRO x.a.P x.a.prog)
    (hrt : rt' = x.rt) :
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
        NX ∗ PX ∗ NsCells x.a.C ns' ∗ SlotW t fw ∗ SavedW t ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R) ⊢
      RetMem T x t ra R ns' x' φ' rt' := by
  subst hrt
  simp only [RetMem, nsOutR_def, Nat.sub_self, roomBytes_zero, sepConj_emp]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono hN (sepConj_mono hP
      (sepConj_mono (entails_refl _) (sepConj_mono_left (e80_slot72 t fw hfw))))))))))

omit [XHost] in
/-- **The `ordinary` arm of `nestPos`** (:1209-1212): the reduct `w` mentions no member and no hole; the answer is
`w` when the input does, else the input. -/
theorem e80_nestPos_ord {σ : Type} [I : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx}
    {fuel : Nat} {prog : List NestHole} {dep kb : Nat} {e w : Handle} {ns : NestState} {s s1 : σ} {b : Bool}
    (hw : whnf (σ := σ) mode fe checkFuel dep e s = .ok (w, s1))
    (hocc : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) w s1 = .ok (false, s1))
    (hocc2 : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) e s1 = .ok (b, s1)) :
    nestPosF2 (σ := σ) mode fe ctx (fuel + 1) prog dep kb e ns s =
      .ok ((NestFieldKind.ordinary, (if b then w else e), ns), s1) := by
  rw [nestPosF2]
  cases b <;>
    simp only [bind, StateT.bind, Except.bind, hw, hocc, hocc2, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, reduceIte] <;> rfl

/-- The register facts of the entry block (zero-extended u32 words, the 64-bit sum of the hole bound): every
`setWidth`, shift and sum written out, then `omega`. -/
macro "e80n" : tactic => `(tactic| (
  (try simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
  simp only [lo32, hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat, NestCtx.hiAt, Nat.reducePow, Nat.pow_zero, Nat.div_one,
    BitVec.ushiftRight_zero, Handle, List.getD_cons_succ, List.getD_cons_zero] at *
  omega))

set_option maxHeartbeats 8000000 in
/-- **The entry region.** -/
theorem r_entry80 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.PosFileCode.fnIbNestPos k)
    (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩, hnw⟩, hfu⟩,
    ⟨hka, hra, hnsacc, harea⟩, -⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive, hkbf, hhi, hfvm, hsrt⟩ := hregs
  have hdep64 : x.a.dep < 2 ^ 64 := by rw [← hcx]; exact BitVec.isLt _
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have q96 : t.regs.rsp.toBitVec - 104#64 + 8#64 = t.regs.rsp.toBitVec - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q88 : t.regs.rsp.toBitVec - 96#64 + 8#64 = t.regs.rsp.toBitVec - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q80 : t.regs.rsp.toBitVec - 88#64 + 8#64 = t.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q72 : t.regs.rsp.toBitVec - 80#64 + 8#64 = t.regs.rsp.toBitVec - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q64 : t.regs.rsp.toBitVec - 72#64 + 8#64 = t.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q56 : t.regs.rsp.toBitVec - 64#64 + 8#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q48 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q40 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [pre_eq]
  unfold NctxFix ProgRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun pw => wpS_sepExists fun cw => ?_
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm _ (List.length cw = 11 ∧ _)]
  simp only [sepConj_pure_left_comm _ (BitVec.toNat pw = _ ∧ _)]
  refine wpS_pureL fun hpw => wpS_pureL fun hcw => ?_
  obtain ⟨hc1, hc2, hc3, -, -, -, -, -, -, -, -, -, hcrd⟩ := id hcw
  obtain ⟨hp1, hprd⟩ := id hpw
  have e80_hi_nowrap : x.a.ctx.nP + x.a.ctx.names.length + x.a.prog.length < 2 ^ 64 := hhi
  have hn32 : x.a.ctx.names.length < 2 ^ 32 := by rw [← hc2]; exact BitVec.isLt _
  have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 112) (by lia)
  rw [← hsp', frame104 h104, e80_region72]
  rw [memRegion_eight (s.regs.rsp.toBitVec - 104#64 + 40#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun a5 => ?_
  rw [memRegion_eight (s.regs.rsp.toBitVec - 104#64 + 48#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun a6 => ?_
  rw [memRegion_eight (s.regs.rsp.toBitVec - 104#64 + 56#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun a7 => ?_
  rw [memRegion_eight (s.regs.rsp.toBitVec - 104#64 + 64#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun a8 => ?_
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← hdi, ← hdx]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  have hCrd : RdOK s.regs.rdi.toBitVec 88 := hdi ▸ hcrd
  have hPrd : RdOK s.regs.rdx.toBitVec 8 := hdx ▸ hprd
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  have he32 : x.a.e < 2 ^ 32 := e80_live32 hrep.1 hlive
  have e104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  xnormt
  xrun hk
  · xend
    exact ibKWC.out_end (T := T) (sig := npSig nd) (a := x) (t := t)
      (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      GiveUp.exhausted h140 h150 hdf hkept (e80_end_any hm (by xent))
  · xend
    exact ibKWC.out_end (T := T) (sig := npSig nd) (a := x) (t := t)
      (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      GiveUp.decline h140 h150 hdf hkept (e80_end_any hm (by xent))
  rename_i hult _ hz
  have hguard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    rw [← hsp']
    first
      | (simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult; lia)
      | (simp [BitVec.ult, BitVec.lt_def] at hult; lia)
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfu1 : x.a.fuel ≠ 0 := by
    intro h0
    have : s.regs.rsi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsi, h0]; rfl)
    rw [this] at hz; simp at hz
  obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero hfu1
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 104#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hfix : PosFix T c nd f x t :=
    { S := by rw [← h140]; exact h14
      B := by rw [← h150]; exact h15
      rep := hrep
      live := hlive
      top := hφ
      slack := hlim
      need := by rw [← hsp']; exact hneed'
      ndc := hnd
      cslack := hc
      fuel := hfu
      room0 := hroom
      acc := hka
      racc := hra
      nsacc := hnsacc
      area := by rw [← hsp']; exact harea
      al := by rw [← hsp']; exact hal
      saved := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      k32 := hn32
      guard := hguard
      nsroom := hnw.2
      kbf := hkbf
      dep64 := hdep64
      nw := hnw
      hbnd := hhi
      fvm := hfvm
      srt := hsrt }
  e80callK hwh with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, false, x.lo, x.lim, ⟨x.a.e, x.a.dep⟩⟩ : ConLecheX86.F2.Prove.F7.KArgs T.V HD)
    (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, h14]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨e80_zext32 hr9 he32, hcx, hlive⟩
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; lia
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea8
  case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibKWC.out_end_of (T := T) (sig := npSig nd) (a := x) (t := t)
      (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      hg' ?_ ?_ hkept (e80_end_any hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
  case hret =>
    intro s1 v1 σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hw : @whnf RState T.I x.a.mode x.fe checkFuel x.a.dep x.a.e x.σ = .ok (v1, σ1) := by
      show T.I.whnf x.fe x.a.dep x.a.e x.σ = _
      rw [T.whnf_eq]; exact hrun1
    have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
    have hl1 : LiveE σ1.store v1 := hres1.2
    have hv32 : v1 < 2 ^ 32 := e80_live32 hrep1.1 hl1
    have hG1 : ConLecheX86.F2.Prove.F7.KGeom T.V x.x x1 := hgeo1
    have hwf1 : (T.I.store σ1).WF := by rw [T.store_eq]; exact hrep1.1.wf
    have hle1 : LiveE σ1.store x.a.e := LiveE.ext hext1 hlive
    have hrd80 : RdOK (s.regs.rsp.toBitVec - 80#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hrd88 : RdOK (s.regs.rsp.toBitVec - 88#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    e80callK hno with (⟨x.S, x.B, x.fe, x1, σ1, φ1, false, x.lo, x.lim,
        ⟨cw.getD 1 0#64, x.a.ctx.names, x.a.ctx.nP, x.a.ctx.hiAt x.a.prog.length, v1⟩⟩ :
        ConLecheX86.F2.Prove.F7.KArgs T.V NestN.NOA) (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, h14]
      xent
    case h14 => first | exact h14 | simpa using h14
    case h15 => first | exact h15 | simpa using h15
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, ?_, hl1, Nat.lt_trans hn32 (by decide)⟩ <;> e80n
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφ
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; lia
    case hacc => exact hka.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibKWC.out_end_of (T := T) (sig := npSig nd) (a := x) (t := t)
        (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        hg' ?_ ?_ hkept (e80_end_any hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h140
      · rw [F7.callEntry_r15]; exact h150
    case hret =>
      intro s2 v2 σ2 x2 φ2 hrun2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hM2 : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) v1 σ1 =
          .ok (v2, σ2) := hrun2
      have hO2 := @nestOcc_run RState T.I σ1 hwf1 x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) v1
        (by rw [T.store_eq]; exact hl1) hv32
      have hE2 := hO2.symm.trans hM2
      simp only [Except.ok.injEq, Prod.mk.injEq] at hE2
      obtain ⟨-, hσ2⟩ := hE2
      rw [← hσ2] at hM2 hrep2 hext2 hext2_pk
      have hpk2 : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x2.img :=
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk
      have hr2 : s2.regs.rax.toBitVec.toNat = v2.toNat := hres2
      have hG2 : ConLecheX86.F2.Prove.F7.KGeom T.V x.x x2 := ConLecheX86.F2.Prove.F7.KGeom.trans hG1 hgeo2
      xrun hk
      ·
        rename_i hnz
        have hv2 : v2 = true := resB_true hr2 hnz
        rw [hv2] at hM2
        xcut (.occ ⟨v1, σ1, x2, φ2, x.rt⟩ [s.regs.rsi.toBitVec - 1#64, s.regs.r8.toBitVec,
          BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec),
          pw + (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
            BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))),
          x.a.P, a5, a6, a7, a8])
        · refine ⟨⟨?_, hdi, ?_, ?_, ?_, h140, h150, ?_, hkept⟩,
            ⟨hw, hrep2, IGeom.of_kgeom T hG2, hka.of_geom hG2, hext1, Nat.le_trans hφ2 hφ1, hpk2,
              Nat.le_refl _, hroom, hl1, hv32, hG2.2.2.1, hM2⟩,
            ⟨rfl, ?_, hr8, e80_zext32 hr9 he32, ?_, rfl⟩, hfix⟩
          · first | rfl | (rw [hsp']) | (show _ = _; rw [← hsp'])
          · first | rfl | (rw [hsp']) | (show _ = _; rw [← hsp'])
          · rw [← hcx]; simp
          · e80n
          · first | rfl | exact hdf
          · show (s.regs.rsi.toBitVec - 1#64).toNat + 1 = x.a.fuel
            have := s.regs.rsi.toBitVec.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          · e80n
        · simp only [hsp', h14, hdi, hdx, hbx0, hbp0, h120, h130] at hm
          refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (e80_occMem T x t ra R (hrt := rfl)
            ⟨v1, σ1, x2, φ2, x.rt⟩ _
            (by rw [NctxFix]; exact Entails.sepExists_right cw (Entails.pure_right hcw (entails_refl _)))
            (by rw [ProgRO]; exact Entails.sepExists_right pw (Entails.pure_right hpw (entails_refl _))))) hm
          simp only [SlotW, SavedW, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
            memRegion_zero, sepConj_emp, emp_sepConj, q96, q88, q80, q72, q64, q56, q48, q40]
          first | xent | xentU
        all_goals first
          | (simp only [posMeas]; exact X86WP.Loop.lex_lt_of_lt (by decide) (by decide))
          | (simp only [posMeas, lex, mW]; lia)
          | decide
      rename_i hz2
      have hv2 : v2 = false := resB_false hr2 hz2
      rw [hv2] at hM2
      e80callK hno with (⟨x.S, x.B, x.fe, x2, σ1, φ2, false, x.lo, x.lim,
          ⟨cw.getD 1 0#64, x.a.ctx.names, x.a.ctx.nP, x.a.ctx.hiAt x.a.prog.length, x.a.e⟩⟩ :
          ConLecheX86.F2.Prove.F7.KArgs T.V NestN.NOA) (frame := F3)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, h14]
        xent
      case h14 => first | exact h14 | simpa using h14
      case h15 => first | exact h15 | simpa using h15
      case hregs =>
        refine ⟨rfl, ?_, ?_, ?_, ?_, hle1, Nat.lt_trans hn32 (by decide)⟩ <;> e80n
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
      case hlo => exact hlim
      case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; lia
      case hacc => exact hka.of_geom hG2
      case hxacc => trivial
      case harea => exact harea8
      case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ibKWC.out_end_of (T := T) (sig := npSig nd) (a := x) (t := t)
          (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns))
          (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
          hg' ?_ ?_ hkept (e80_end_any hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h140
        · rw [F7.callEntry_r15]; exact h150
      case hret =>
        intro s3 v3 σ3 x3 φ3 hrun3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hM3 : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) x.a.e σ1 =
            .ok (v3, σ3) := hrun3
        have hO3 := @nestOcc_run RState T.I σ1 hwf1 x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length)
          x.a.e (by rw [T.store_eq]; exact hle1) he32
        have hE3 := hO3.symm.trans hM3
        simp only [Except.ok.injEq, Prod.mk.injEq] at hE3
        obtain ⟨-, hσ3⟩ := hE3
        rw [← hσ3] at hM3 hrep3 hext3 hext3_pk
        have hpk3 : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x3.img :=
          ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.trans hext1 hext2) hext3 hpk2 hext3_pk
        have hr3 : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
        have hG3 : ConLecheX86.F2.Prove.F7.KGeom T.V x.x x3 := ConLecheX86.F2.Prove.F7.KGeom.trans hG2 hgeo3
        have hrun : ∀ b : Bool, v3 = b →
            @nestPosF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.dep x.a.kb x.a.e x.a.ns x.σ =
              .ok ((NestFieldKind.ordinary, (if b then v1 else x.a.e), x.a.ns), σ1) := by
          intro b hb
          rw [hg]
          exact e80_nestPos_ord (I := T.I) hw hM2 (hb ▸ hM3)
        xrun hk
        ·
          rename_i hnz3
          have hv3 : v3 = true := resB_true hr3 hnz3
          xcut (.ret (NestFieldKind.ordinary, v1, x.a.ns) σ1 x3 φ3 x.rt)
          · refine ⟨⟨?_, ?_, ?_, h140, h150, ?_, hkept⟩,
              ⟨by rw [hrun true hv3]; rfl, hrep3, IGeom.of_kgeom T hG3, hka.of_geom hG3, hext1,
                Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), hpk3, Nat.le_refl _, hroom, hl1, hnw.2,
                hG3.2.2.1⟩,
              hfix⟩
            · first | rfl | (simp [nkCode]) | e80n
            · e80n
            · first | rfl | (rw [hsp']) | (show _ = _; rw [← hsp'])
            · first | rfl | exact hdf
          · simp only [hsp', h14, hdi, hdx, hbx0, hbp0, h120, h130] at hm
            refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (e80_retMem T x t ra R x.a.ns x3 φ3 x.rt
              [s.regs.rsi.toBitVec - 1#64, s.regs.r8.toBitVec,
                BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec),
                pw + (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
                  BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))),
                x.a.P, a5, a6, a7, a8] rfl
              (by rw [NctxFix]; exact Entails.sepExists_right cw (Entails.pure_right hcw (entails_refl _)))
              (by rw [ProgRO]; exact Entails.sepExists_right pw (Entails.pure_right hpw (entails_refl _))) rfl)) hm
            simp only [SlotW, SavedW, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
              memRegion_zero, sepConj_emp, emp_sepConj, q96, q88, q80, q72, q64, q56, q48, q40]
            xent
          all_goals first
            | (simp only [posMeas]; exact X86WP.Loop.lex_lt_of_lt (by decide) (by decide))
            | (simp only [posMeas, lex, mW]; lia)
            | decide
        rename_i hz3
        have hv3 : v3 = false := resB_false hr3 hz3
        xcut (.ret (NestFieldKind.ordinary, x.a.e, x.a.ns) σ1 x3 φ3 x.rt)
        · refine ⟨⟨?_, ?_, ?_, h140, h150, ?_, hkept⟩,
            ⟨by rw [hrun false hv3]; rfl, hrep3, IGeom.of_kgeom T hG3, hka.of_geom hG3, hext1,
              Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), hpk3, Nat.le_refl _, hroom, hle1, hnw.2,
              hG3.2.2.1⟩,
            hfix⟩
          · first | rfl | (simp [nkCode]) | e80n
          · e80n
          · first | rfl | (rw [hsp']) | (show _ = _; rw [← hsp'])
          · first | rfl | exact hdf
        · simp only [hsp', h14, hdi, hdx, hbx0, hbp0, h120, h130] at hm
          refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (e80_retMem T x t ra R x.a.ns x3 φ3 x.rt
            [s.regs.rsi.toBitVec - 1#64, s.regs.r8.toBitVec,
              BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec),
              pw + (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
                BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))),
              x.a.P, a5, a6, a7, a8] rfl
            (by rw [NctxFix]; exact Entails.sepExists_right cw (Entails.pure_right hcw (entails_refl _)))
            (by rw [ProgRO]; exact Entails.sepExists_right pw (Entails.pure_right hpw (entails_refl _))) rfl)) hm
          simp only [SlotW, SavedW, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
              memRegion_zero, sepConj_emp, emp_sepConj, q96, q88, q80, q72, q64, q56, q48, q40]
          xent
        all_goals first
          | (simp only [posMeas]; exact X86WP.Loop.lex_lt_of_lt (by decide) (by decide))
          | (simp only [posMeas, lex, mW]; lia)
          | decide

end ConLecheX86.F2.Prove.F11.Nest.Pos
