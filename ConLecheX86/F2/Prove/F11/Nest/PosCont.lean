import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.Prove.Lib.ConstLsLen
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkPure
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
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

namespace ConLecheX86.F2.Prove.F11.Nest.PosCont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.PosCont
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## The call rule at a fuel-indexed contract -/

theorem meets_atFuel_wargsK {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {wargs : IArgs T α → Prop} {fu : α → Nat} {g d : Nat} {e : Int64}
    (h : (atFuel T (ibKWC T sig wpre m wargs) fu g).Meets d e) :
    (ibKWC T sig wpre m (fun a => wargs a ∧ fu a.a ≤ g)).Meets d e :=
  fun y Rr rr tt hcall hargs hacc hstk =>
    h y Rr rr tt hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

omit [XHost] in
/-- A give-up's memory: the caller's frame is there, everything else is any heap. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- **The `.const` arm of `nestPos`** (:1242-1246): the reduct's head is a stored constant that is no member of
`ctx.names`, so the model's answer is `nestCont`'s at one less fuel, with the reduct as the handle. -/
theorem nestPos_const {σ : Type} [I : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx}
    {fuel : Nat} {prog : List NestHole} {dep kb : Nat} {e w hd n us : Handle} {ns ns2 : NestState}
    {vw : NodeE} {args : List Handle} {kk : NestFieldKind} {s s1 s2 : σ}
    (hw : whnf (σ := σ) mode fe checkFuel dep e s = .ok (w, s1))
    (hocc : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) w s1 = .ok (true, s1))
    (hvw : (IndCtx.store s1).viewE? w = some vw) (hnp : ∀ a b, vw ≠ .forallE a b)
    (hargs : getAppArgs (σ := σ) coreWalkFuel w s1 = .ok (args, s1))
    (hhd : getAppFn (σ := σ) coreWalkFuel w s1 = .ok (hd, s1))
    (hvhd : (IndCtx.store s1).viewE? hd = some (.const n us))
    (hmem : ctx.names.contains n = false)
    (hcont : nestContF2 (σ := σ) mode fe ctx fuel prog kb n us args ns s1 = .ok ((kk, ns2), s2)) :
    nestPosF2 (σ := σ) mode fe ctx (fuel + 1) prog dep kb e ns s = .ok ((kk, w, ns2), s2) := by
  have htag : tagOf (σ := σ) w s1 = .ok (ConLecheX86.Prove.F11.Dread.tagE vw, s1) :=
    ConLecheX86.Prove.F11.Dread.tagOf_run hvw
  have hview : view (σ := σ) hd s1 = .ok (NodeE.const n us, s1) :=
    ConLecheX86.Prove.F11.WalkPureAux.view_run hvhd
  have htf : (ConLecheX86.Prove.F11.Dread.tagE vw == ETag.forallE) = false := by
    cases vw with
    | forallE a b => exact absurd rfl (hnp a b)
    | _ => rfl
  rw [nestPosF2]
  simp only [bind, StateT.bind, Except.bind, hw, hocc, Bool.not_true, Bool.false_eq_true, ite_false,
    htag, htf, hargs, hhd, hview, hmem, hcont]
  rfl

/-- Eight bytes off the front of a region, at the address the stepper writes. -/
theorem region8 (a : BitVec 64) (nn : Nat) (hn : nn + 8 ≤ 2 ^ 64) :
    memRegion a (8 + nn) = memRegion a 8 ∗ memRegion (a + 8#64) nn := by
  rw [memRegion_split a 8 nn (by lia)]

/-- **The frame's 72 bytes as the eight spans the region gives back**: the seven slot words this function keeps
as cells, and the sixteen bytes of the args descriptor it handed to `ib_nest_cont`. An equation, so that the
exit's entailment is closed by cancellation (a cell covers its own span: `hpick_region_of_pts64`). -/
theorem region72 (b : BitVec 64) :
    memRegion b 72 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 16 := by
  have e1 : memRegion b 72 = memRegion b 8 ∗ memRegion (b + 8#64) 64 := by
    rw [← region8 b 64 (by decide)]
  have e2 : memRegion (b + 8#64) 64 = memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 56 := by
    rw [show b + 16#64 = b + 8#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 8#64) 56 (by decide)]
  have e3 : memRegion (b + 16#64) 56 = memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 48 := by
    rw [show b + 24#64 = b + 16#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 16#64) 48 (by decide)]
  have e4 : memRegion (b + 24#64) 48 = memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 40 := by
    rw [show b + 32#64 = b + 24#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 24#64) 40 (by decide)]
  have e5 : memRegion (b + 32#64) 40 = memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 32 := by
    rw [show b + 40#64 = b + 32#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 32#64) 32 (by decide)]
  have e6 : memRegion (b + 40#64) 32 = memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 24 := by
    rw [show b + 48#64 = b + 40#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 40#64) 24 (by decide)]
  have e7 : memRegion (b + 48#64) 24 = memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 16 := by
    rw [show b + 56#64 = b + 48#64 + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← region8 (b + 48#64) 16 (by decide)]
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- A 32-bit cell is four owned bytes. -/
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- **The argument array's bytes**: `k` 32-bit cells are `4 k` owned bytes (the step the open `ArgsOwn` goal
needs for the array, once its address is named). -/
theorem words32_region (a : BitVec 64) (vs : List (BitVec 32)) (hk : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil =>
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp at hk; lia)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by simp at hk; lia))

/-- **The descriptor's sixteen bytes**: the two words of `ArgsOwn`'s record (the other step the open goal
needs). -/
theorem desc_region (D a len : BitVec 64) : (D ↦₆₄* [a, len]) ⊢ memRegion D 16 :=
  words64_region D [a, len] (by simp)

theorem args_region {D a : BitVec 64} {args : List Handle} (hk : 4 * args.length ≤ 2 ^ 64) :
    (⌜args.length < 2 ^ 64 ∧ (∀ x ∈ args, x < 2 ^ 32) ∧ RdOK D 16 ∧ RdOK a (4 * args.length)⌝ ∗
        (D ↦₆₄* [a, BitVec.ofNat 64 args.length]) ∗
        X86WP.Heap.pointsToWords32 a (args.map (BitVec.ofNat 32))) ⊢
      memRegion D 16 ∗ memRegion a (4 * args.length) := by
  refine pure_elim fun _ => ?_
  refine sepConj_mono (desc_region D a (BitVec.ofNat 64 args.length)) ?_
  have h := words32_region a (args.map (BitVec.ofNat 32)) (by rw [List.length_map]; exact hk)
  rwa [List.length_map] at h

/-- **The area below the frame base is the spine buffer and the area below the buffer**: the `m` bytes of the
arguments `spine_fill` wrote, the padding the text took above them, and `[lo, sp)`. An equation, as
`region72`. -/
theorem regionBuf {lo b sp : BitVec 64} {bs m : Nat} (hsp : sp = b - BitVec.ofNat 64 bs)
    (hm : m ≤ bs) (hbs : bs < 2 ^ 64) (hlo : lo.toNat + bs ≤ b.toNat) :
    memRegion lo (b.toNat - lo.toNat) =
      memRegion sp m ∗ memRegion (sp + BitVec.ofNat 64 m) (bs - m) ∗
        memRegion lo (sp.toNat - lo.toNat) := by
  rw [bufSplit hlo hbs, ← hsp,
    show memRegion sp bs = memRegion sp m ∗ memRegion (sp + BitVec.ofNat 64 m) (bs - m) from by
      rw [← memRegion_split sp m (bs - m) (by lia)]; congr 1; lia,
    sepConj_assoc]

/-! ## The region -/

set_option maxHeartbeats 2000000 in
/-- **`ib_nest_pos__cont`: the args descriptor and `ib_nest_cont`.** The call is at `fuel - 1`, so `hcont` is
used at a strictly smaller fuel index. -/
theorem r_cont' {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack) (hns : nd + 112 ≤ cStackSlack)
    (hcont : ∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (x : IArgs T NPA) (hnw : nestW T (·.ns) x) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : ConLecheX86.F2.Prove.F11.Nest.Pos.WAt T) (q : SpAt) (n us : Handle) (fw : List (BitVec 64)) :
    (ConLecheX86.F2.Prove.F11.Nest.Pos.cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.cont u q n us fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhd, hmemok, hslot, hspslot, hfix⟩ := hpre
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩ :
      ∃ a b c d e f g h i, fw = [a, b, c, d, e, f, g, h, i] := by
    match fw, hslot.len with
    | [a, b, c, d, e, f, g, h, i], _ => exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  have hrspl := t.regs.rsp.toBitVec.isLt
  have hr104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hroom := hspok.room
  rw [hr104] at hroom
  have hbs16 : q.bs % 16 = 0 := by rw [hspok.bs]; exact round16_mod _
  have h4a : 4 * q.args.length ≤ q.bs := by rw [hspok.bs]; exact le_round16 _
  have hqspn : q.sp.toNat = t.regs.rsp.toBitVec.toNat - (104 + q.bs) := by
    rw [hspok.sp]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hslack := hfix.slack
  have hlosp : x.lo.toNat + cStackSlack ≤ q.sp.toNat := by lia
  have hneed' : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hregs.rsp]; lia
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have hal16 := hfix.al
    rw [hregs.rsp, hqspn]
    lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 104 + q.bs + 8) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (104 + q.bs + 8) = s.regs.rsp.toBitVec - 8#64 from by
      rw [hregs.rsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hqspn]; lia] at hb
  have hrd16 : RdOK (s.regs.rbp.toBitVec + 56#64) 16 := by
    refine hsr.within ?_
    rw [show s.regs.rbp.toBitVec + 56#64 - s.regs.rbp.toBitVec = 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp
  have hrdargs : RdOK q.sp (4 * q.args.length) := by
    refine RdOK.within_wr hfix.area.2.2 ?_
    rw [show (q.sp - x.lo).toNat = q.sp.toNat - x.lo.toNat from by
      have := x.lo.isLt; simp only [BitVec.toNat_sub]; lia]
    have := hfix.area.1
    simp only [cStackSlack] at hlosp
    lia
  have hargs64 : q.args.length < 2 ^ 64 := by
    have hl := hspok.len; simp only [coreWalkFuel] at hl; lia
  obtain ⟨vw, hvw0⟩ := Option.isSome_iff_exists.mp hwok.live
  have hvw : (@IndCtx.store RState T.I u.σ).viewE? u.w = some vw := by rw [T.store_eq]; exact hvw0
  have hvhd : (@IndCtx.store RState T.I u.σ).viewE? q.hd = some (NodeE.const n us) := by
    rw [T.store_eq]; exact hhd
  have hnpv : ∀ a b : Handle, vw ≠ NodeE.forallE a b := by
    intro a b he; exact hspok.notPi a b (he ▸ hvw0)
  have hnotin : x.a.ctx.names.contains n = false := by
    have h := hmemok.none
    rw [List.take_of_length_le (Nat.le_refl _)] at h
    simpa using h
  have hf0 : w0.toNat + 1 = x.a.fuel := by have h := hslot.fuel; simpa using h
  have hkb : w1.toNat = x.a.kb := by have h := hslot.kb; simpa using h
  have hhi : w3.toNat = x.a.ctx.hiAt x.a.prog.length := by have h := hslot.hi; simpa using h
  have hP : w4 = x.a.P := by have h := hslot.prog; simpa using h
  have hna : w5.toNat = q.args.length := by have h := hspslot.nargs; simpa using h
  have hhd6 : w6.toNat = q.hd := by have h := hspslot.hd; simpa using h
  have hw5 : w5 = BitVec.ofNat 64 q.args.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hna, Nat.mod_eq_of_lt w5.isLt]
  have hsum : x.a.ctx.nP + x.a.ctx.names.length + x.a.prog.length < 2 ^ 64 := by
    have hw3 := w3.isLt
    rw [hhi] at hw3
    simpa only [NestCtx.hiAt] using hw3
  have hgf : w0.toNat < f := by have := hfix.fuel; lia
  simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.PosMem, ConLecheX86.F2.Prove.F11.Nest.Pos.PosRecs, SlotW, SpineBuf, memRegion_zero, emp_sepConj, ← hregs.rbp, ← hregs.rbx]
  rw [show ([w0, w1, w2, w3, w4, w5, w6, w7, w8] : List (BitVec 64)) =
      [w0, w1, w2, w3, w4, w5, w6] ++ [w7, w8] from rfl]
  simp only [WordList.words_append, List.length_cons, List.length_nil, X86WP.Heap.pointsToWords64_cons,
    X86WP.Heap.pointsToWords64_nil, sepConj_emp]
  rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * (6 + 1)) + 8#64 =
      s.regs.rbp.toBitVec + 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * (6 + 1)) =
      s.regs.rbp.toBitVec + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  refine ConLecheX86.F2.Prove.F11.wpS_callKWC T (F := ?F1) (by xtgt) (meets_atFuel_wargsK T (hcont w0.toNat hgf))
    (⟨x.S, x.B, x.fe, u.x, u.σ, u.φ, x.lo, x.lim, x.rb, u.rt, x.rl,
      ⟨x.a.mode, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, w0.toNat, x.a.kb, q.hd, n, us,
        s.regs.rbp.toBitVec + 56#64, q.sp, q.args, x.a.ns⟩⟩ : IArgs T NCA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
    ?hret ?hend
  case hmem =>
    simp only [IAt, ncSig, ArgsOwn, sepConj_assoc, sepConj_pure_left_comm,
      X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, sepConj_emp]
    rw [hregs.rbx, hregs.rsp, hw5,
      show s.regs.rbp.toBitVec + 56#64 + 8#64 = s.regs.rbp.toBitVec + 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine Entails.pure_right ⟨hargs64, hspok.a32, hrd16, hrdargs⟩ ?_
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hfix.S
  case h15 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hfix.B
  case hregs =>
    exact ⟨hregs.rbx, rfl, hP, hkb, hhd6, rfl, hhd, hspok.live, hsum,
      Replace.FvMapOK.mono hwok.ext hfix.fvm, Leaf.LiveL.ext hwok.ext hfix.srt,
      ConLecheX86.Prove.Lib.ConstLsLen.lsLen_of_const hwok.rep.1.wf (by rw [← T.store_eq]; exact hvhd)⟩
  case hrep => exact hwok.rep
  case htop => exact Nat.le_trans hwok.φle hfix.top
  case hlo => exact hfix.slack
  case hneed => exact hneed'
  case hroom => exact hwok.room
  case hwarg => exact ⟨⟨hnw.1, hnw.2.mono hwok.rtle⟩, Nat.le_refl _⟩
  case hacc => exact hwok.acc
  case hracc => exact hfix.racc.mono hwok.rtle hwok.room.le2
  case hxacc => exact hfix.nsacc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hregs.df
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of (T := T) (sig := npSig nd)
      (wpre := fun y : NPA => NsCells y.C y.ns) (w := nestW T (·.ns))
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      (st := s') hg' ?_ ?_ hregs.kept ?_))
    · rw [callEntry_r14]; exact hregs.r14
    · rw [callEntry_r15]; exact hregs.r15
    · exact end_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    simp only [IAt, ncSig, nsOutR_def, sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pureL fun hnsr => ?_
    xrun hk
    xcut (ConLecheX86.F2.Prove.F11.Nest.Pos.Cut.ret (v.1, u.w, v.2) σ1 x1 φ1 rt1)
    · refine ⟨⟨hres1, ?_, hregs.rbp, hregs.r14, hregs.r15, rfl, hregs.kept⟩,
        ⟨?_, hrep1, IGeom.trans T hwok.geo hgeo1, hka1, hwok.ext.trans hext1,
          Nat.le_trans hφ1 hwok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hwok.ext) hext1 hwok.ext_pk hext1_pk), Nat.le_trans hwok.rtle hrt1, hroom1, hwok.live.ext hext1, hnsr,
          henv1.trans hwok.env⟩,
        hfix⟩
      ·
        have h13 := hregs.r13
        have hw32 := hwok.w32
        have hw64 : u.w < 2 ^ 64 :=
          Nat.lt_of_lt_of_le hw32 (Nat.pow_le_pow_right (by decide) (by decide))
        simp only [BitVec.toNat_setWidth]
        rw [h13, Nat.mod_eq_of_lt hw32, Nat.mod_eq_of_lt hw64]
      ·
        rw [← hf0]
        exact nestPos_const (I := T.I) hwok.run hwok.occ hvw hnpv hspok.argsRun hspok.hdRun hvhd
          hnotin hM1
    ·
      have hargsback : ArgsOwn (s.regs.rbp.toBitVec + 56#64) q.sp q.args ⊢
          memRegion (s.regs.rbp.toBitVec + 56#64) 16 ∗ memRegion q.sp (4 * q.args.length) := by
        rw [ArgsOwn]
        exact args_region (by have hl := hspok.len; simp only [coreWalkFuel] at hl; lia)
      have hbt : (s.regs.rbp.toBitVec).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
        rw [hregs.rbp]; exact hr104
      refine SepProp.Satisfies.mono (SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left hargsback)))))) ?_) hm
      rw [hregs.rsp]
      simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.RetMem, nsOutR_def, memRegion_zero, emp_sepConj, ← hregs.rbp]
      have hle1 : x.rt.toNat ≤ u.rt.toNat := hwok.rtle
      have hle2 : u.rt.toNat ≤ rt1.toNat := hrt1
      have hsum : rt1.toNat - x.rt.toNat = (u.rt.toNat - x.rt.toNat) + (rt1.toNat - u.rt.toNat) := by
        lia
      have hb64 : (u.rt.toNat - x.rt.toNat) + (rt1.toNat - u.rt.toNat) ≤ 2 ^ 64 := by
        have h3 := rt1.isLt; lia
      rw [hsum, roomBytes_split x.rt (u.rt.toNat - x.rt.toNat) (rt1.toNat - u.rt.toNat) hb64,
        span_end hle1]
      rw [region72 s.regs.rbp.toBitVec,
        regionBuf (lo := x.lo) (b := s.regs.rbp.toBitVec) (sp := q.sp) (bs := q.bs)
          (m := 4 * q.args.length) (by rw [hregs.rbp]; exact hspok.sp) h4a (by lia) (by lia)]
      xent
    · simp only [ConLecheX86.F2.Prove.F11.Nest.Pos.posMeas, lex, mW]; lia

end ConLecheX86.F2.Prove.F11.Nest.PosCont
