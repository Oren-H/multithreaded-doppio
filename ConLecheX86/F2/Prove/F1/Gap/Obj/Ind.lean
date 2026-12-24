import ConLecheX86.F2.Prove.F1.Gap.Obj.ObjIdC
import ConLecheX86.F2.Prove.F1.Gap.Obj.DescTie
import ConLecheX86.Prove.F1.PgInd
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedInd

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PgInd hiding pgIndC IndRes pre_eq post_eq Cut cuts grantI pg_rej pg_end pg_ret r_entry pgInd_meets_code
open ConLecheX86.Prove.F1.Obj hiding objC objlistC ObjRes ListRes dObj dList
open ConLecheX86.Prove.F1.Desc hiding DescImg descWords descWords_length descWords_get0 descWords_get1 descWords_get2 descAcc_of rowWords
open ConLecheX86.Prove.F1.PlacedObj (objC objlistC ObjRes ListRes dObj dList ObjV ObjR DescImg)
open X86WP.Heap.SepProp
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

/-! ## The contract -/

/-- **What a return of `pg_ind` gives** (besides the cells `c'`): the text's value `v` decodes to the declaration `dN`; LREC and the areas hold the declaration `d`, which is `dN` by places: the
two are the same once their numbers are looked up. The rest as in `PgInd.IndRes`. -/
def IndRes (q : Rd) (x : IArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ n v dN d, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧ parseValue (Json.skipWs (line x.L)) = some (v, (line x.L).drop n) ∧
    decodeInductive v = .ok dN ∧ ConLecheX86.Model.Renum.declIds q.m.names.word q.m.exprs.word dN = ConLecheX86.Model.Renum.declIds q.r.names.word q.r.exprs.word d ∧
    IndLRec (lrecOf c'.IA.W) c' d ∧ (reset x.c).Keep c' (Span 0 10) (fun _ => False) ∧ c'.OK ∧ IndApartAt (lrecOf c'.IA.W) c' d

variable [XHost]

/-- **`pg_ind`'s contract** (grant 344: the saved `rbx`, a callee's return cell and `pi_obj`'s grant at rank 2). -/
def pgIndC : Contract (IArgs × Rd) where
  pre y _ := (((y.1.p ↦ᵣ y.1.L) ∗ Desc.DescImg ∗ ObjCells y.1.S y.1.c ∗ BaseCells y.1.S y.1.c ∗ ((y.1.S + 1280#64) ↦₆₄* y.1.lr)) ∗ y.2.cells y.1.S)
  args y t := (t.regs.rdi.toBitVec = y.1.p ∧ LineInv y.1.L ∧ t.regs.r14.toBitVec = y.1.S ∧ Fits y.1.c.LA ∧ Fits y.1.c.IA ∧ Fits y.1.c.RA ∧ y.1.lr.length = 8) ∧
    y.2.ok ∧ Spans y.2.cs y.1.p y.1.L
  post y _ s := ∃∗ c' : Cells, ⌜IndRes y.2 y.1 s.regs.rdx.toBitVec c'⌝ ∗
    (((y.1.p ↦ᵣ y.1.L) ∗ Desc.DescImg ∗ ObjCells y.1.S c' ∗ BaseCells y.1.S y.1.c ∗ ((y.1.S + 1280#64) ↦₆₄* lrecOf c'.IA.W)) ∗ y.2.cells y.1.S)
  ends _ t a s := GiveUpAt t a s
  acc y _ := (X86WP.RdOK y.1.p y.1.L.length ∧ ObjAcc y.1.S y.1.c ∧ X86WP.RdOK (y.1.S + 752#64) 8 ∧ X86WP.RdOK (y.1.S + 776#64) 8 ∧ X86WP.RdOK (y.1.S + 800#64) 8 ∧
    X86WP.WrOK (y.1.S + 1280#64) 64) ∧ y.2.acc y.1.S

theorem pre_eq (x : IArgs) (Q : Rd) (t : MachineData) :
    pgIndC.pre (x, Q) t = ((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S x.c ∗ BaseCells x.S x.c ∗ ((x.S + 1280#64) ↦₆₄* x.lr)) ∗ Q.cells x.S := by rw [PlacedObj.descImg_tie]; rfl

theorem post_eq (x : IArgs) (Q : Rd) (t s : MachineData) :
    pgIndC.post (x, Q) t s = ∃∗ c' : Cells, ⌜IndRes Q x s.regs.rdx.toBitVec c'⌝ ∗
      (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S c' ∗ BaseCells x.S x.c ∗ ((x.S + 1280#64) ↦₆₄* lrecOf c'.IA.W)) ∗ Q.cells x.S) := by rw [PlacedObj.descImg_tie]; rfl

/-! ## The cut -/

inductive Cut | entry

def cuts (x : IArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pg_ind"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pgIndC.args (x, Q) s ∧ pgIndC.acc (x, Q) s ∧
        StackAt 344 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 344) 344 ∗ (pgIndC.pre (x, Q) t.noMem ∗ R))
  meas
    | .entry => fun _ => 1

omit [XHost] in
/-- The grant below the entry `rsp`: the saved `rbx`, a callee's return cell, `pi_obj`'s grant at rank 2. -/
theorem grantI (q : BitVec 64) :
    memRegion (q - BitVec.ofNat 64 344) 344 =
      memRegion (q - BitVec.ofNat 64 8) 8 ∗ (memRegion (q - BitVec.ofNat 64 16) 8 ∗
        memRegion (q - BitVec.ofNat 64 16 - BitVec.ofNat 64 (dObj 2)) (dObj 2)) := by
  have step : ∀ (q : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (q - BitVec.ofNat 64 d) d =
        memRegion (q - 8#64) 8 ∗ memRegion ((q - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun q d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step q 344 (by lia) (by lia), step (q - 8#64) (344 - 8) (by lia) (by lia)]
  have e16 : q - 8#64 - 8#64 = q - 16#64 := by rw [BitVec.sub_sub]; rfl
  rw [e16]
  rfl

/-- A jump to `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem pg_rej {x : IArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) :
    pgIndC.Outcome 344 (x, Q) R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A give-up of a callee: the contract's end, the caller's frame unchanged. -/
theorem pg_end {x : IArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pgIndC.Outcome 344 (x, Q) R ra t ⟨st, a⟩ :=
  Or.inr ⟨hg, hm⟩

/-- A return of `pg_ind`: what the contract's outcome asks, from the result and the memory. -/
theorem pg_ret {x : IArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : IndRes Q x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 344) 344 ∗
      (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cf ∗ BaseCells x.S x.c ∗
        ((x.S + 1280#64) ↦₆₄* lrecOf cf.IA.W)) ∗ (Q.cells x.S ∗ R))) :
    pgIndC.Outcome 344 (x, Q) R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [← SepProp.sepConj_assoc (_ ∗ DescImg ∗ _)] at hm
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  rw [post_eq]
  exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)

/-- The object of the text is a declaration, the same once looked up. -/
theorem indV_dec {q : Rd} {v : Json} {o0 : ObjRec} {ts : List IndTypeRec} {cs : List IndCtorRec} {rs : List IndRecRec} (h : decodeK 5 v = .ok o0)
    (hr : ObjR q o0 (ofDecl (.ind ts cs rs))) : ∃ dN, decodeInductive v = .ok dN ∧
      ConLecheX86.Model.Renum.declIds q.m.names.word q.m.exprs.word dN = ConLecheX86.Model.Renum.declIds q.r.names.word q.r.exprs.word (.ind ts cs rs) := by
  unfold decodeK at h
  simp only [show ((5 : Nat) = 1) = False by decide, show ((5 : Nat) = 2) = False by decide, show ((5 : Nat) = 3) = False by decide,
    show ((5 : Nat) = 4) = False by decide, ↓reduceIte] at h
  cases hd : decodeInductive v with
  | error e => rw [hd] at h; cases h
  | ok dN =>
    rw [hd] at h; cases h
    obtain ⟨ts', cs', rs', rfl⟩ := decodeInductive_ind hd
    exact ⟨_, rfl, hr⟩

/-! ## The region -/

set_option maxHeartbeats 1000000 in
theorem r_entry {kk : Nat} (hk : XInfixAt PgInd.code kk)
    (hobj : (objC 2).Meets (dObj 2) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : IArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x Q R ra t).Region (pgIndC.Outcome 344 (x, Q) R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hdi, hLI, hS, hfL, hfI, hfR, hlr8⟩, hqok, hqs⟩,
    ⟨⟨hrL, hacc, hr752, hr776, hr800, hw1280⟩, hqa⟩, hstk⟩ := hpre
  replace hqs : Spans Q.cs x.p x.L := hqs
  replace hdi : s.regs.rdi.toBitVec = x.p := hdi
  replace hLI : LineInv x.L := hLI
  replace hS : s.regs.r14.toBitVec = x.S := hS
  replace hfL : Fits x.c.LA := hfL
  replace hfI : Fits x.c.IA := hfI
  replace hfR : Fits x.c.RA := hfR
  replace hlr8 : x.lr.length = 8 := hlr8
  replace hrL : RdOK x.p x.L.length := hrL
  replace hacc : ObjAcc x.S x.c := hacc
  have hacc0 := hacc
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hacc0
  rw [← hS] at hr56 hw64 hwL760 hwI784 hwR808 hr752 hr776 hr800 hw1280
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hlr⟩ := len8 hlr8
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hdo : dObj 2 = 328 := rfl
  have hsr : RdOK (s.regs.rsp.toBitVec - 16#64) 24 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hsw : WrOK (s.regs.rsp.toBitVec - 16#64) 24 := hstk.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  rw [pre_eq, SepProp.sepConj_assoc (_ ∗ DescImg ∗ _), grantI, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, BaseCells_def, hlr, ← hS]
  simp only [pointsToWords64_cons, pointsToWords64_nil]
  xnormt
  xrun hk
  xcallHe hws with (⟨x.p, x.L⟩ : LineArgs) (frame := f1)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hLI⟩
  case hacc => exact hrL
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres1
    obtain ⟨j, hj, hrd1, -, hnolf1, hwsd1⟩ := hres1
    simp only [X86WP.afterCall] at hrd1 hj hnolf1 hwsd1
    simp only [SkipWs.skipWsC, X86WP.afterCall, Reg64s.get64, MachineData.noMem, memRegion_zero]
    rw [ObjList.ro_split x.p x.L (c := j) (by lia), ← hrd1]
    xnormt
    xrun hk
    · xend
      exact pg_rej hm (by simp only [← SepProp.sepConj_assoc]; exact ObjList.any_frame) hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept
    · rename_i hroom
      have hfI' : x.c.IA.b.toNat + 8 * x.c.IA.W.length < 2 ^ 64 := hfI
      have h10 : 10 ≤ x.c.IA.W.length := room10 (by lia) hroom
      have hokr : (reset x.c).OK := reset_ok hfL hfI hfR h10
      have hqsj : Spans Q.cs s1.regs.rdx.toBitVec (x.L.drop j) := by rw [hrd1]; exact hqs.drop (by lia)
      have hLj : LineInv (x.L.drop j) := ObjList.lineInv_drop hLI hnolf1
      have hrLj : RdOK s1.regs.rdx.toBitVec (x.L.drop j).length := by
        rw [List.length_drop]; exact ObjList.rd_from hrL hrd1 (by lia) (by lia)
      xcallHe hobj with ((⟨s1.regs.rdx.toBitVec, x.L.drop j, 5, x.S, reset x.c, 0⟩, Q) : OArgs × Rd) (frame := f2)
      case hd => rw [hdo]; lia
      case hmem =>
        simp only [objC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
        simp only [reset_def, Nat.mul_zero, BitVec.add_zero, Nat.reduceMul]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨⟨rfl, hLj, rfl, (by decide : 1 ≤ 5), (by decide : 5 ≤ 5), (by decide : rank 5 ≤ 2), ?_, hS, hokr, ?_⟩, hqok, hqsj⟩
        · show x.c.IA.b = (areaOf 5 (reset x.c)).b + BitVec.ofNat 64 (8 * 0)
          simp only [areaOf_def, reset_def, Nat.mul_zero, BitVec.add_zero]
          rfl
        · show 0 + blockWords 5 ≤ (areaOf 5 (reset x.c)).n
          rw [bw5, areaOf_def, reset_def]; simp
      case hacc => exact ⟨⟨hrLj, objAcc_reset hacc⟩, hqa⟩
      case hstk =>
        show StackAt (dObj 2) (s.regs.rsp.toBitVec - 8#64 - 8#64)
        rw [hdo]
        refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;>
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hend =>
        intro ra' a' s' hends hm'
        refine X86WP.Runs.done (Or.inl (pg_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept) ?_))
        repeat (first | with_reducible exact hm' | replace hm' := ObjList.any_absorbL hm')
      case hret =>
        intro s2 _
        simp only [objC]
        refine ObjList.wpS_open1 (fun c' hres' => ?_)
        obtain ⟨q, v, w, o, hrdq, hq, hnolfq, hval, hvw, hdec, hblk', hkeep', hok', -, -, hfr'⟩ := hres'
        simp only [X86WP.afterCall] at hrdq
        simp only [List.length_drop] at hq
        simp only [X86WP.afterCall, Reg64s.get64]
        have hbI : c'.IA.b = x.c.IA.b := hkeep'.2.2.1.1
        have hlI : c'.IA.W.length = x.c.IA.W.length := hkeep'.2.2.1.2.1
        rw [ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, words10 c'.IA.b c'.IA.W (by lia), hbI, ← hS]
        xnormt
        xrun hk
        rw [lrec_cells s.regs.r14.toBitVec]
        generalize hlq : s.regs.r14.toBitVec + 1280#64 = lq at hw1280 ⊢
        xrun hk
        xend
        dsimp only at hnolfq hval hdec hblk' hkeep'
        have h10x : 10 ≤ c'.IA.W.length := by lia
        have h54 : ¬ ((5 : Nat) = 4) := by decide
        simp only [h54, ↓reduceIte, bw5] at hkeep'
        obtain ⟨d, hdI, ho⟩ : ∃ d, decodeInductive w = .ok d ∧ o = ofDecl d := by
          unfold decodeK at hdec
          simp only [show ((5 : Nat) = 1) = False by decide, show ((5 : Nat) = 2) = False by decide,
            show ((5 : Nat) = 3) = False by decide, show ((5 : Nat) = 4) = False by decide, ↓reduceIte] at hdec
          cases hd : decodeInductive w with
          | error e => rw [hd] at hdec; cases hdec
          | ok d => rw [hd] at hdec; cases hdec; exact ⟨d, rfl, rfl⟩
        obtain ⟨ts, cs, rs, rfl⟩ := decodeInductive_ind hdI
        subst ho
        obtain ⟨o0, hdec0, hor⟩ := hvw _ hdec
        obtain ⟨dN, hdN, hdR⟩ := indV_dec hdec0 hor
        have hb : BlockAt 5 c'.LA c'.IA c'.RA 0 (.ind ts cs rs) := hblk'
        rw [BlockAt_ind] at hb
        obtain ⟨-, hT, hC, hR⟩ := hb
        refine pg_ret c' ?_ (by first | rfl | exact hdf) hsaved hkept ?_ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · refine ⟨j + q, v, dN, .ind ts cs rs, ?_, by lia, NatList.nolf_add hnolf1 hnolfq, ?_, hdN, hdR, ?_, hkeep', hok',
            ?_⟩
          · show s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (j + q)
            rw [hrdq, hrd1, BitVec.ofNat_add, BitVec.add_assoc]
          · have hl : line (x.L.drop j) = (line x.L).drop j := (NatList.line_drop_eq (by lia) hnolf1).symm
            rw [← hwsd1, ← hl, hval, hl, List.drop_drop]
          · rw [IndLRec_def, lrecOf_def]
            exact ⟨ts, cs, rs, rfl, rfl, rfl, rfl, hT, hC, hR⟩
          ·
            have hfr5 := hfr'
            rw [fresh_ind] at hfr5
            obtain ⟨-, -, hTn, -⟩ := hT
            obtain ⟨-, -, hCn, -⟩ := hC
            obtain ⟨-, -, hRn, -⟩ := hR
            simp only [Nat.zero_add] at hfr5 hTn hCn hRn
            rw [IndApartAt_def]
            intro ts' cs' rs' heq ot oc oR hTl hCl hRl
            cases heq
            have hTl' : ListIn c'.IA.b c'.IA.n 20 (c'.IA.W.getD 8 0#64) (c'.IA.W.getD 9 0#64) ot := hTl
            have hCl' : ListIn c'.IA.b c'.IA.n 10 (c'.IA.W.getD 3 0#64) (c'.IA.W.getD 4 0#64) oc := hCl
            have hRl' : ListIn c'.IA.b c'.IA.n 15 (c'.IA.W.getD 6 0#64) (c'.IA.W.getD 7 0#64) oR := hRl
            rw [wOff_of_listIn hok'.2.1 hTl', wOff_of_listIn hok'.2.1 hCl', wOff_of_listIn hok'.2.1 hRl', hTn, hCn,
              hRn] at hfr5
            exact hfr5
        · show m ⊨ _
          rw [lrec_fold, ← words10 x.c.IA.b c'.IA.W h10x] at hm
          rw [← hsp, grantI, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, BaseCells_def, lrecOf_def, ← hS,
            hlq, hbI, ObjList.ro_split x.p x.L (c := j) (by lia), ← hrd1]
          xnormt
          xsep hm

/-- **`pg_ind` meets its contract** on every host that holds its code, at every placement `kk`, given
`pi_obj`'s contract at rank bound 2 and `ps_skip_ws`'s. -/
theorem pgInd_meets_code {kk : Nat} (hk : XInfixAt PgInd.code kk)
    (hobj : (objC 2).Meets (dObj 2) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    pgIndC.Meets 344 (Kraken.Labels.label! "pg_ind") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨x, Q⟩ := y
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x Q R ra t).runs_label (fun | .entry => r_entry hk hobj hws x Q R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PlacedInd
