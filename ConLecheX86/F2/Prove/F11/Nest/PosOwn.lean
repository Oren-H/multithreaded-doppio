import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos

open_if_ns ConLecheX86.F2.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.F9 (words32RO_splitB)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## The epilogue's frame, from the frame base -/

/-- Weakening of a `wpS` precondition. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- **The memory at the return**: the 104 bytes of the frame given back to the stack area, the return cell
left for the caller. -/
theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h104 : lo.toNat + 104 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 104#64) 72 ∗ memRegion lo ((r - 104#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [ConLecheX86.Prove.F11.Nest.Pos.frame104 h104]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

omit [XHost] in
/-- `ret_mem` from the frame's base `b` (the `rbp` of the epilogue): the return cell is `b + 104`, the four
saved words `b + 72 … b + 96`, the slot bytes `[b, b + 72)`. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h104 : lo.toNat + 104 ≤ (b + 104#64).toNat)
    (hm : m ⊨ ((b + 104#64) ↦₆₄ ra) ∗ ((b + 96#64) ↦₆₄ v1) ∗ ((b + 88#64) ↦₆₄ v2) ∗
      ((b + 80#64) ↦₆₄ v3) ∗ ((b + 72#64) ↦₆₄ v4) ∗ memRegion b 72 ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 104#64) 8 ∗
      ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 104#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h := @ret_mem m (b + 104#64) lo ra v1 v2 v3 v4 A B C D E R h104
  rw [e1, e2, e3, e4, e5] at h
  exact h hm

/-! ## The member scan: the list facts and the two pieces of the NCTX put back -/

omit [XHost] in
/-- One round: a name that is not among the first `i` and differs from the `i`-th is not among the first
`i + 1`. -/
theorem notmem_succ {ns : List Nat} {n i : Nat} (hi : i < ns.length) (h : n ∉ ns.take i)
    (hne : ns.getD i 0 ≠ n) : n ∉ ns.take (i + 1) := by
  rw [List.take_add_one]
  intro hm
  rcases List.mem_append.1 hm with h1 | h2
  · exact h h1
  · rw [List.getElem?_eq_getElem hi] at h2
    simp only [Option.toList_some, List.mem_singleton] at h2
    exact hne (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact h2.symm)

omit [XHost] in
/-- At the end of the scan: not among the first `i ≥ |ns|` is not among all of them. -/
theorem notmem_all {ns : List Nat} {n i : Nat} (hge : ns.length ≤ i) (h : n ∉ ns.take i) :
    n ∉ ns.take ns.length := by
  rwa [List.take_of_length_le (Nat.le_refl _), ← List.take_of_length_le hge]

omit [XHost] in
/-- A word of the frame's slots that a store at another slot did not touch. -/
theorem getD_set_ne {ws : List (BitVec 64)} {j k : Nat} (h : j ≠ k) (v : BitVec 64) :
    (ws.set j v).getD k 0#64 = ws.getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
/-- The slot a store wrote. -/
theorem getD_set_self {ws : List (BitVec 64)} {j : Nat} (h : j < ws.length) (v : BitVec 64) :
    (ws.set j v).getD j 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
/-- The `i`-th name differs from the head's name when their u32 cells differ (the scan's `je` not taken). -/
theorem name_ne {ns : List Nat} {n i : Nat} (hi : i < ns.length) {r : BitVec 64} (hr : r.toNat = n)
    (hne : (u32l ns).getD i 0#32 ≠ BitVec.setWidth 32 r) : ns.getD i 0 ≠ n := by
  intro he
  refine hne ?_
  have h1 : (u32l ns).getD i 0#32 = BitVec.ofNat 32 (ns.getD i 0) := by
    simp only [u32l, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  rw [h1, he]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr]

/-- The cut's memory with the names array apart is the memory with the NCTX whole (`nctxRest_fix`). -/
theorem posRecsN_recs (x : IArgs T NPA) (ns : NestState) (np : BitVec 64) :
    PosRecsN T x ns np ⊢ PosRecs T x ns := by
  rw [PosRecsN, PosRecs, ← sepConj_assoc]
  exact sepConj_mono_left (ConLecheX86.Prove.F11.Nest.Pos.nctxRest_fix _ _ _ _)

/-- The same, inside the cut's memory. -/
theorem posMemN_mem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (u : WAt T)
    (fw : List (BitVec 64)) (bf : SepProp) (b np : BitVec 64) :
    PosMemN T x t ra R u fw bf b np ⊢ PosMem T x t ra R u fw bf b := by
  rw [PosMemN, PosMem]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (posRecsN_recs T x x.a.ns np))))))))

omit [XHost] in
/-- A give-up leaves any heap. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The model: `nestPosF2` at one fuel, on the spine path -/

/-! ## The three regions proved here -/

/-- **`ib_nest_pos__mem`: one round of the member scan over `ctx.names`.** -/
theorem r_mem {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (n us : Handle) (i : Nat) (np : BitVec 64)
    (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.mem u q n us i np fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhd, hmemok, hslot, hspslot, hfix, hrsi, hrax, hrcx, hrdx, hnames⟩ := hpre
  xrun hk
  · rename_i hge
    have hge' : x.a.ctx.names.length ≤ i := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; lia
    xcut (Cut.cont u q n us fw)
    · exact ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, hregs.df,
        hregs.kept⟩, hwok, hspok, hhd, ⟨Nat.le_refl _, notmem_all hge' hmemok.none⟩, hslot, hspslot, hfix⟩
    · exact SepProp.Satisfies.mono
        (posMemN_mem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp np) hm
    · simp only [posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; lia
  · rename_i hlt
    have hlt' : i < x.a.ctx.names.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    have hjl : s.regs.rsi.toBitVec.toNat < (u32l x.a.ctx.names).length := by
      simp only [u32l, List.length_map]; lia
    have hrd : RdOK s.regs.rcx.toBitVec (4 * x.a.ctx.names.length) := by rw [hrcx]; exact hnames.rd
    simp only [PosMemN, PosRecsN, ← hrcx]
    rw [hsRO_eq s.regs.rcx.toBitVec x.a.ctx.names,
      words32RO_splitB s.regs.rcx.toBitVec s.regs.rsi.toBitVec (u32l x.a.ctx.names) hjl]
    xrun hk
    · xend
      exact ibKWC.out_end (T := T) (sig := npSig nd) (a := x) (t := t)
        (wpre := fun y : NPA => NsCells y.C y.ns) (w := nestW T (·.ns))
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        GiveUp.reject hregs.r14 hregs.r15 hregs.df hregs.kept (end_any hm (by xent))
    · rename_i hne
      have hne' : x.a.ctx.names.getD i 0 ≠ n := by
        refine name_ne hlt' hrax ?_
        rw [← hrsi]
        intro he
        rw [beq_eq_false_iff_ne] at hne
        exact hne he.symm
      have hk32 := hfix.k32
      xcut (Cut.mem u q n us (i + 1) np fw)
      · refine ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, hregs.df,
          hregs.kept⟩, hwok, hspok, hhd, ⟨by lia, notmem_succ hlt' hmemok.none hne'⟩, hslot, hspslot,
          hfix, ?_, hrax, hrcx, hrdx, hnames⟩
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrsi]
        lia
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [PosMemN, PosRecsN, ← hrcx, memRegion_zero, emp_sepConj]
        rw [hsRO_eq s.regs.rcx.toBitVec x.a.ctx.names,
          words32RO_splitB s.regs.rcx.toBitVec s.regs.rsi.toBitVec (u32l x.a.ctx.names) hjl]
        xent
      · simp only [posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; lia

/-- **`ib_nest_pos__hargs`: the index count into slot 56, the counter to zero.** -/
theorem r_hargs {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hargs u q i nIdx fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhd, hhole, hslot, hspslot, hfix, hrdx⟩ := hpre
  have hlen := hslot.len
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  simp only [PosMem, ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp]
  xrun hk
  xcut (Cut.hocc u q i nIdx 0 (fw.set 7 s.regs.rdx.toBitVec))
  · refine ⟨⟨hregs.rsp, hregs.rbx, hregs.rbp, ?_, hregs.r13, hregs.r14, hregs.r15, hregs.df,
      hregs.kept⟩, hwok, hspok, hhd, hhole, ⟨Nat.zero_le _, by simp⟩,
      ⟨by rw [List.length_set]; exact hlen, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, hfix⟩
    · simp
    · rw [getD_set_ne (by decide)]; exact hslot.fuel
    · rw [getD_set_ne (by decide)]; exact hslot.kb
    · rw [getD_set_ne (by decide)]; exact hslot.e
    · rw [getD_set_ne (by decide)]; exact hslot.hi
    · rw [getD_set_ne (by decide)]; exact hslot.prog
    · rw [getD_set_ne (by decide)]; exact hspslot.nargs
    · rw [getD_set_ne (by decide)]; exact hspslot.hd
    · show ((fw.set 7 s.regs.rdx.toBitVec).getD 7 0#64).toNat = nIdx
      rw [getD_set_self (by lia)]; exact hrdx
  · refine SepProp.Satisfies.mono ?_ hm
    simp only [PosMem, ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp, memRegion_zero, emp_sepConj]
    xent
  · simp only [posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; lia

omit [XHost] in
private theorem sepConj_pure_rightT {φ : Prop} (h : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_comm, pure_sepConj_of_true h]

/-- **`ib_nest_pos__ret`: the epilogue.** The whole model answer is in the cut (`RetOK`), so this region is the
stack pointer put back, the four pops and `ibKWC.out_ret`. -/
theorem r_ret {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (_hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : NestFieldKind × Handle × NestState) (σ' : RState) (x' : ConLecheX86.F2.Prove.F7.KImg T.V) (φ' : Nat)
    (rt' : BitVec 64) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.ret v σ' x' φ' rt') := by
  xenter hk
  obtain ⟨⟨hax, hdx, hbp, h14, h15, hdf, hkept⟩,
    ⟨hrun, hrep, hgeo, hkacc, hext, hφle, hext_pk, hrtle, hroom, hlive, hnsr, henv⟩, hfix⟩ := hpre
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; lia
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_ent (P' :=
    ((s.regs.rbp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rbp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rbp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rbp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rbp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rbp.toBitVec 72 ∗
      memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) ∗
      ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ nsOutR x.a.C v.2.2 x.rt rt' ∗ R) ?_ ?_
  · simp only [RetMem, ConLecheX86.Prove.F11.Nest.Pos.SavedW, memRegion_zero, emp_sepConj, hb]
    simp only [show s.regs.rbp.toBitVec + 104#64 - 32#64 = s.regs.rbp.toBitVec + 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rbp.toBitVec + 104#64 - 24#64 = s.regs.rbp.toBitVec + 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rbp.toBitVec + 104#64 - 16#64 = s.regs.rbp.toBitVec + 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rbp.toBitVec + 104#64 - 8#64 = s.regs.rbp.toBitVec + 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rbp.toBitVec + 104#64 - 104#64 = s.regs.rbp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [hb, show s.regs.rbp.toBitVec + 104#64 - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    at hsr hsw
  xrun hk
  xend
  refine ibKWC.out_ret (T := T) (sig := npSig nd) (a := x) (t := t)
    (wpre := fun y : NPA => NsCells y.C y.ns) (w := nestW T (·.ns))
    (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
    v σ' x' φ' rt' ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hrun, ⟨hax, hdx, hlive⟩, hrep, hgeo, hkacc, hext, hφle, hext_pk, hrtle, hroom⟩ henv ?_
  · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb]
    refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (by rw [← hb]; lia)
      (SepProp.Satisfies.mono (by simp only [npSig]; rw [sepConj_pure_rightT hnsr]; xent) hm)

end ConLecheX86.F2.Prove.F11.Nest.Pos
