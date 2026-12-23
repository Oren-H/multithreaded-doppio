import ConLecheX86.F2.Prove.Nat.SuccPredCode
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.BigLend
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Nat.ViewSlice
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Nat.SuccPred
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.SuccPred

open ConLecheX86 ConLecheX86.Pilot
open ConLecheX86.Prove.Nat.SuccPred (take_split add_one sub_one size_le natAddOwnC natAddOwn_meets natSubOwnC
  natSubOwn_meets wpS_pure push_rd)
open ConLecheX86.Prove.Nat.Node (LimbCells)
open ConLecheX86.F2.Prove.Nat.View (bit11_set32 bit11_clr32 limbsAt limbsAt_length arena_limbs slice_rd2)

/-! ## The answer -/

/-- The pad of a literal below `2^64` is the returned handle (`st_mk_natlit`'s post). -/
theorem litPad_lt {img : StoreImg2} {v : Nat} {s : MachineData} (hv : v < 2 ^ 64) :
    Node.litPad img v s = s.regs.rax.toBitVec.toNat := by
  simp only [Node.litPad, hv, ↓reduceIte]

theorem made_of {st : Store} {img : StoreImg2} {g : GenImg} {lr L : BitVec 64} {lsp o : List (BitVec 64)}
    {v p : Nat} {t s : MachineData} (hl : o.length = lsp.length) (hp : Node.litPad img v s = p) :
    (GenMadePost2 (st.mkNatLitC2 v) img g [2] p t s ∗ LitCell t.regs.r14.toBitVec lr) ∗
      (((t.regs.r14.toBitVec + 712#64) ↦₆₄ L) ∗
        ((t.regs.r14.toBitVec + 720#64) ↦₆₄ BitVec.ofNat 64 lsp.length) ∗ (L ↦₆₄* o)) ⊢
    Node.MadePost st img g lr L lsp v t s := by
  subst hp
  unfold Node.MadePost
  refine SepProp.sepConj_mono_right ?_
  refine X86WP.Heap.Entails.sepExists_right o ?_
  unfold LimbCells
  rw [hl]
  exact SepProp.pure_intro rfl

theorem succ_post_of {x : Node.SuccArgs} {t s : MachineData} {o : List (BitVec 64)} {p : Nat}
    (hl : o.length = x.lsp.length) (hp : Node.litPad x.img (x.n + 1) s = p)
    (hsz : ConLeche.Cached.natSizeBytes (x.n + 1) ≤ ConLecheX86.Prove.Nat.Node.maxNat) :
    (GenMadePost2 (x.st.mkNatLitC2 (x.n + 1)) x.img x.g [2] p t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
      (((t.regs.r14.toBitVec + 712#64) ↦₆₄ x.L) ∗
        ((t.regs.r14.toBitVec + 720#64) ↦₆₄ BitVec.ofNat 64 x.lsp.length) ∗ (x.L ↦₆₄* o)) ⊢
    ⌜ConLeche.Cached.natSizeBytes (x.n + 1) ≤ ConLecheX86.Prove.Nat.Node.maxNat⌝ ∗
      Node.MadePost x.st x.img x.g x.lr x.L x.lsp (x.n + 1) t s :=
  SepProp.entails_trans (made_of hl hp) (SepProp.pure_intro hsz)

variable [XHost]

/-- A give-up end of `nat_succ`: the frame kept. -/
theorem s_exit {dg : Nat} {x : Node.SuccArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    {P : SepProp} (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P)
    (hP : P ⊢ anyHeap ∗ R) :
    Node.succC.Outcome (dg + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A give-up end of `nat_pred`: the frame kept. -/
theorem p_exit {dg : Nat} {x : Node.SuccArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    {P : SepProp} (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P)
    (hP : P ⊢ anyHeap ∗ R) :
    Node.predC.Outcome (dg + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-! ## `nat_succ` -/

inductive CutS | entry | big

def scuts (dg : Nat) (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutS where
  lab | .entry => "nat_succ" | .big => "nat_succ__big"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ Node.succC.args x s ∧ Node.succC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24)
    | .big => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ Node.succC.args x s ∧ Node.succC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (Node.succC.pre x t.noMem ∗ R))
    | .big => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (Node.succC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .big => fun _ => 0

set_option maxHeartbeats 1000000 in
theorem rs_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (scuts dg x R ra t).Region (Node.succC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hdi, hnode, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnode
  have hspan := hok.wf2.span _ ent hent
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  obtain ⟨hwS, hwB, hwA, hwL', hwP⟩ := id hsa
  rw [hev] at hspan
  obtain ⟨hs1, hs2⟩ := hspan
  replace hs2 := Nat.le_trans hs2 (Nat.le_refl x.st.top)
  replace hs1 := Nat.le_trans hs1 (Nat.le_refl x.h)
  replace htop : x.st.top ≤ x.st.cap := htop
  have hw6 : 6 ≤ (Node.e (.natLit x.n)).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    split <;> omega
  have hfld := (hok.arena.node x.h ent hent).2
  rw [hev] at hfld
  have hnb : (fld (hdrAt x.img.us x.h) 11 1 = 1) = (2 ^ 64 ≤ x.n) := hpay.natBit2 _ _ hnode
  have hhw : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by omega
  have hws : x.img.us.length ≤ 2 ^ 32 := by omega
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hwB
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  simp only [Node.succC, Node.EntryCells, LimbCells, StoreCells2, HotCells, HotCellsApp2, MachineData.noMem]
  rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  ·
    xcut .big
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩
    · simp only [Node.succC, Node.EntryCells, LimbCells, StoreCells2, HotCells, HotCellsApp2, MachineData.noMem]
      rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
      xsep hm
  ·
    xcut .big
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩
    · simp only [Node.succC, Node.EntryCells, LimbCells, StoreCells2, HotCells, HotCellsApp2, MachineData.noMem]
      rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
      xsep hm
  ·
    have hbit : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by assumption
    have hc : decide (18446744073709551616 ≤ 1 + (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat) =
        false := by assumption
    rw [hdi] at hbit hc
    have hsmall : x.n < 2 ^ 64 := by
      have h : ¬ (fld (hdrAt x.img.us x.h) 11 1 = 1) := bit11_clr32 hbit
      rw [hnb] at h
      omega
    have hv : u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n :=
      (hfld : x.n < 2 ^ 64 → u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n) hsmall
    rw [hv] at hc
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall] at hc
    xcallH hnl with (⟨x.st, x.img, x.g, x.n + 1, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, StoreCells2, HotCells, HotCellsApp2]
      xnormt
      xent
    case hal => bv_omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      show (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) + 1#64).toNat = x.n + 1
      rw [hdi, hv, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by omega)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (succ_post_of (o := x.lsp) rfl (litPad_lt (by omega)) ?_)))) ?_
        · rw [ConLecheX86.Prove.Nat.Node.natSizeBytes_small (by omega)]; decide
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64] at hm ⊢
        rw [h14, h15] at hm
        xsep hm

set_option maxHeartbeats 2000000 in
theorem rs_big {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hadd : natAddOwnC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmake : ConLecheX86.F2.Prove.Nat.Big.makeOwnC.Meets dg (Kraken.Labels.label! "nat_make"))
    (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (scuts dg x R ra t).Region (Node.succC.Outcome (dg + 16) x R ra t) .big := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hdi, hnode, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hws : x.img.us.length ≤ 2 ^ 32 := by omega
  obtain ⟨hwS, hwB, hwA, hwL', hwP⟩ := id hsa
  simp only [Node.succC, Node.EntryCells, LimbCells, MachineData.noMem]
  rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  xcallH hview with (⟨x.st, x.img, x.h, x.n⟩ : ConLecheX86.F2.Prove.Nat.View.Args)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Nat.View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hok, hpay, hnode, hdi⟩
  case hacc => exact hsa
  case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 _
    simp only [ConLecheX86.F2.Prove.Nat.View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_pure fun hres => ?_
    obtain ⟨i, hrax, hik, hval, hcan⟩ := hres
    replace hrax : s1.regs.rax.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i) := hrax
    replace hik : i + 2 * s1.regs.rdx.toBitVec.toNat ≤ x.img.us.length := hik
    replace hval : natOfWords (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat) = x.n := hval
    replace hcan : Canonical (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat) := hcan
    have hsl : (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat).length = s1.regs.rdx.toBitVec.toNat :=
      limbsAt_length _ _ _
    xrun hk
    simp only [StoreCells2]
    rw [arena_limbs s.regs.r15.toBitVec x.img.us i s1.regs.rdx.toBitVec.toNat hik]
    xcallH hadd with (⟨s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i), s.regs.rsp.toBitVec - 8#64, x.L,
        limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat, [1#64], x.lsp⟩ : ConLecheX86.Pilot.Args)
    case hd => omega
    case hmem =>
      simp only [natAddOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
      xnormt
      xent
    case hal => bv_omega
    case hdf => rfl
    case hargs =>
      refine ⟨hrax, ?_, rfl, rfl, rfl, rfl, by rw [hsl]; omega, by simp, hl53⟩
      show s1.regs.rdx.toBitVec = BitVec.ofNat 64 (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat).length
      rw [hsl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    case hacc => exact ⟨slice_rd2 hwB hik hws, push_rd hdg hW, hwL⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 _
      simp only [natAddOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.Prove.Nat.wpS_open fun o' ho => ?_
      xrun hk
      ·
        have hne : (s2.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        have hle : (16777216#64).ult s2.regs.rax.toBitVec = false := by assumption
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hle
        replace ho : AddResult ⟨s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i), s.regs.rsp.toBitVec - 8#64, x.L,
          limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat, [1#64], x.lsp⟩ s2.regs.rax.toBitVec o' := ho
        obtain ⟨hlo, hres⟩ := ho
        dsimp only at hlo hres
        split at hres
        · exact absurd hne (by rw [hres.1]; decide)
        obtain ⟨hr, hv, -, -⟩ := hres
        rw [add_one, hval] at hv
        have hsz := size_le hv (by omega) (by simp only [List.length_take]; omega)
        rw [take_split x.L o' s2.regs.rax.toBitVec.toNat (by omega)]
        xcallH hmake with (⟨x.st, x.img, x.g, o'.take s2.regs.rax.toBitVec.toNat, x.lr⟩ :
          ConLecheX86.F2.Prove.Nat.Make.Args)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64, StoreCells2]
          rw [arena_limbs s.regs.r15.toBitVec x.img.us i s1.regs.rdx.toBitVec.toNat hik]
          xnormt
          xent
        case hal => bv_omega
        case hdf => rfl
        case hargs =>
          refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
          show s2.regs.rax.toBitVec.toNat = (o'.take s2.regs.rax.toBitVec.toNat).length
          rw [List.length_take]; omega
        case hacc =>
          refine ⟨hsa, hga, X86WP.RdOK.within_wr hwL ?_⟩
          show (x.L - x.L).toNat + 8 * (o'.take s2.regs.rax.toBitVec.toNat).length ≤ 8 * x.lsp.length
          rw [BitVec.sub_self]; simp only [BitVec.toNat_zero, List.length_take]; omega
        case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base | refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
        case hret =>
          intro s3 _
          simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          xrun hk
          xend
          refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
          · rw [← hsp]; bv_omega
          · apply sysv_ret_mem (by omega)
            rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
            refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
            refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
              (succ_post_of (o := o') (p := Node.litPad x.img (x.n + 1) s3) hlo
                (by unfold Node.litPad; split <;> rfl) hsz)))) ?_
            rw [take_split x.L o' s2.regs.rax.toBitVec.toNat (by omega)]
            simp only [GenMadePost2, Node.litPad, hv, pointsToWords64_cons, pointsToWords64_nil,
              SepProp.sepConj_emp] at hm ⊢
            rw [h14, h15] at hm
            xsep hm
      ·
        xend
        exact s_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base | refine ConLecheX86.Prove.Nat.Make.any_step ?_))
      ·
        xend
        exact s_exit ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept hm
          (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base | refine ConLecheX86.Prove.Nat.Make.any_step ?_))

/-! ## `nat_pred` -/

inductive CutP | entry | big

def pcuts (dg : Nat) (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutP where
  lab | .entry => "nat_pred" | .big => "nat_pred__big"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ Node.predC.args x s ∧ Node.predC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24)
    | .big => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ Node.predC.args x s ∧ Node.predC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (Node.predC.pre x t.noMem ∗ R))
    | .big => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (Node.predC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .big => fun _ => 0

set_option maxHeartbeats 1000000 in
theorem rp_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts dg x R ra t).Region (Node.predC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩ := hpre
  obtain ⟨⟨⟨hok, hgen, hpay⟩, hlr, hdi, hnode, hl53⟩, hn1⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnode
  have hspan := hok.wf2.span _ ent hent
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  obtain ⟨hwS, hwB, hwA, hwL', hwP⟩ := id hsa
  rw [hev] at hspan
  obtain ⟨hs1, hs2⟩ := hspan
  replace hs2 := Nat.le_trans hs2 (Nat.le_refl x.st.top)
  replace hs1 := Nat.le_trans hs1 (Nat.le_refl x.h)
  replace htop : x.st.top ≤ x.st.cap := htop
  have hw6 : 6 ≤ (Node.e (.natLit x.n)).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    split <;> omega
  have hfld := (hok.arena.node x.h ent hent).2
  rw [hev] at hfld
  have hnb : (fld (hdrAt x.img.us x.h) 11 1 = 1) = (2 ^ 64 ≤ x.n) := hpay.natBit2 _ _ hnode
  have hhw : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by omega
  have hws : x.img.us.length ≤ 2 ^ 32 := by omega
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hwB
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  simp only [Node.predC, Node.EntryCells, LimbCells, StoreCells2, HotCells, HotCellsApp2, MachineData.noMem]
  rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  ·
    xcut .big
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩
    · simp only [Node.predC, Node.EntryCells, LimbCells, StoreCells2, HotCells, HotCellsApp2, MachineData.noMem]
      rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
      xsep hm
  ·
    have hbit : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by assumption
    rw [hdi] at hbit
    have hsmall : x.n < 2 ^ 64 := by
      have h : ¬ (fld (hdrAt x.img.us x.h) 11 1 = 1) := bit11_clr32 hbit
      rw [hnb] at h
      omega
    have hv : u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n :=
      (hfld : x.n < 2 ^ 64 → u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n) hsmall
    xcallH hnl with (⟨x.st, x.img, x.g, x.n - 1, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, StoreCells2, HotCells, HotCellsApp2]
      xnormt
      xent
    case hal => bv_omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      show (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - 1#64).toNat = x.n - 1
      rw [hdi, hv, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by omega)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (made_of (o := x.lsp) rfl (litPad_lt (by omega)))))) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64] at hm ⊢
        rw [h14, h15] at hm
        xsep hm

set_option maxHeartbeats 2000000 in
theorem rp_big {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hsub : natSubOwnC.Meets dg (Kraken.Labels.label! "nat_sub"))
    (hmake : ConLecheX86.F2.Prove.Nat.Big.makeOwnC.Meets dg (Kraken.Labels.label! "nat_make"))
    (x : Node.SuccArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pcuts dg x R ra t).Region (Node.predC.Outcome (dg + 16) x R ra t) .big := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hW⟩ := hpre
  obtain ⟨⟨⟨hok, hgen, hpay⟩, hlr, hdi, hnode, hl53⟩, hn1⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hws : x.img.us.length ≤ 2 ^ 32 := by omega
  obtain ⟨hwS, hwB, hwA, hwL', hwP⟩ := id hsa
  simp only [Node.predC, Node.EntryCells, LimbCells, MachineData.noMem]
  rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  xcallH hview with (⟨x.st, x.img, x.h, x.n⟩ : ConLecheX86.F2.Prove.Nat.View.Args)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Nat.View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hok, hpay, hnode, hdi⟩
  case hacc => exact hsa
  case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 _
    simp only [ConLecheX86.F2.Prove.Nat.View.viewC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine wpS_pure fun hres => ?_
    obtain ⟨i, hrax, hik, hval, hcan⟩ := hres
    replace hrax : s1.regs.rax.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i) := hrax
    replace hik : i + 2 * s1.regs.rdx.toBitVec.toNat ≤ x.img.us.length := hik
    replace hval : natOfWords (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat) = x.n := hval
    replace hcan : Canonical (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat) := hcan
    have hsl : (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat).length = s1.regs.rdx.toBitVec.toNat :=
      limbsAt_length _ _ _
    xrun hk
    simp only [StoreCells2]
    rw [arena_limbs s.regs.r15.toBitVec x.img.us i s1.regs.rdx.toBitVec.toNat hik]
    xcallH hsub with (⟨s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i), s.regs.rsp.toBitVec - 8#64, x.L,
        limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat, [1#64], x.lsp⟩ : ConLecheX86.Prove.Nat.Sub.Args)
    case hd => omega
    case hmem =>
      simp only [natSubOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
      xnormt
      xent
    case hal => bv_omega
    case hdf => rfl
    case hargs =>
      refine ⟨hrax, ?_, rfl, rfl, rfl, rfl, by rw [hsl]; omega, by simp, hl53, hcan, Or.inr (by simp)⟩
      show s1.regs.rdx.toBitVec = BitVec.ofNat 64 (limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat).length
      rw [hsl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    case hacc => exact ⟨slice_rd2 hwB hik hws, push_rd hdg hW, hwL⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 _
      simp only [natSubOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.Prove.Nat.wpS_open fun o' ho => ?_
      xrun hk
      ·
        have hne : (s2.regs.rax.toBitVec == 18446744073709551615#64) = false := by assumption
        replace ho : ConLecheX86.Prove.Nat.Sub.SubResult ⟨s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * i),
          s.regs.rsp.toBitVec - 8#64, x.L, limbsAt x.img.us i s1.regs.rdx.toBitVec.toNat, [1#64], x.lsp⟩
          s2.regs.rax.toBitVec o' := ho
        obtain ⟨hlo, hres⟩ := ho
        dsimp only at hlo hres
        split at hres
        · exact absurd hne (by rw [hres.1]; decide)
        rename_i hfit
        rw [hsl] at hfit
        obtain ⟨hr, hv, -, -⟩ := hres
        rw [hsl] at hr
        rw [sub_one, hval] at hv
        rw [take_split x.L o' s2.regs.rax.toBitVec.toNat (by omega)]
        xcallH hmake with (⟨x.st, x.img, x.g, o'.take s2.regs.rax.toBitVec.toNat, x.lr⟩ :
          ConLecheX86.F2.Prove.Nat.Make.Args)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64, StoreCells2]
          rw [arena_limbs s.regs.r15.toBitVec x.img.us i s1.regs.rdx.toBitVec.toNat hik]
          xnormt
          xent
        case hal => bv_omega
        case hdf => rfl
        case hargs =>
          refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
          show s2.regs.rax.toBitVec.toNat = (o'.take s2.regs.rax.toBitVec.toNat).length
          rw [List.length_take]; omega
        case hacc =>
          refine ⟨hsa, hga, X86WP.RdOK.within_wr hwL ?_⟩
          show (x.L - x.L).toNat + 8 * (o'.take s2.regs.rax.toBitVec.toNat).length ≤ 8 * x.lsp.length
          rw [BitVec.sub_self]; simp only [BitVec.toNat_zero, List.length_take]; omega
        case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base | refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
        case hret =>
          intro s3 _
          simp only [ConLecheX86.F2.Prove.Nat.Big.makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          xrun hk
          xend
          refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
          · rw [← hsp]; bv_omega
          · apply sysv_ret_mem (by omega)
            rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
            refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
            refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
              (made_of (o := o') (p := Node.litPad x.img (x.n - 1) s3) hlo
                (by unfold Node.litPad; split <;> rfl))))) ?_
            rw [take_split x.L o' s2.regs.rax.toBitVec.toNat (by omega)]
            simp only [GenMadePost2, Node.litPad, hv, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp] at hm ⊢
            rw [h14, h15] at hm
            xsep hm
      ·
        xend
        exact p_exit ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept hm
          (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base | refine ConLecheX86.Prove.Nat.Make.any_step ?_))

/-! ## The functions -/

theorem succ_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.succC.Meets (dg + 16) (Kraken.Labels.label! "nat_succ") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (scuts dg x R ra t).runs_label
    (fun | .entry => rs_entry hk dg hdg hnl x R ra t
         | .big => rs_big hk dg hdg hview (natAddOwn_meets hadd) (ConLecheX86.F2.Prove.Nat.Big.makeOwn_meets hmake)
            x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

theorem pred_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hsub : ConLecheX86.Prove.Nat.Sub.natSubC.Meets dg (Kraken.Labels.label! "nat_sub"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.predC.Meets (dg + 16) (Kraken.Labels.label! "nat_pred") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (pcuts dg x R ra t).runs_label
    (fun | .entry => rp_entry hk dg hdg hnl x R ra t
         | .big => rp_big hk dg hdg hview (natSubOwn_meets hsub) (ConLecheX86.F2.Prove.Nat.Big.makeOwn_meets hmake)
            x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

/-- **`nat_succ` meets `succC`**: for the handle `h` of a live natural
literal `n` of a store whose images are in memory, and a limb space `L` of fewer than `2^53` words, the call returns
with the System V registers kept and `rax` the handle of `mkNatLitC2 (n + 1)` (the image of M1's `mkNatLit`; the
store grown, the pad at `litPad`, the limb space's words any, its length kept), with `natSizeBytes (n + 1) ≤
maxNatSize`; or it gives up in the one give-up form (`cl_exhausted`, `cl_reject`), the caller's frame kept. -/
theorem nat_succ_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.succC.Meets (dg + 16) (Kraken.Labels.label! "nat_succ") :=
  succ_meets_code (code_eq_text ▸ hk) dg hdg hview hadd hmake hnl

/-- **`nat_pred` meets `predC`**: for a live natural literal `n ≥ 1`,
`rax` is the handle of `mkNatLitC2 (n - 1)`; or the one give-up form (`cl_exhausted`), the caller's frame kept. -/
theorem nat_pred_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_succ k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hsub : ConLecheX86.Prove.Nat.Sub.natSubC.Meets dg (Kraken.Labels.label! "nat_sub"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    Node.predC.Meets (dg + 16) (Kraken.Labels.label! "nat_pred") :=
  pred_meets_code (code_eq_text ▸ hk) dg hdg hview hsub hmake hnl

end ConLecheX86.F2.Prove.Nat.SuccPred
