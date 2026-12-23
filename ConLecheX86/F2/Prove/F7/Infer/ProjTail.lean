import ConLecheX86.F2.Prove.F7.Infer.ProjBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ProjTail
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-! ## u32 cells from stack bytes -/

/-! ## The arm's buffer: `nk` cells for `spine_fill`, the cell `buf[nk]`, the rest -/

/-! ## Opening the buffer's bytes as cells -/

/-- `call spine_fill` with the stack area below `rsp` whole before and after. -/
theorem pt_fill_call2 [XHost] {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "spine_fill").toBitVec)
    (hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")) {st : Store}
    {img : StoreImg2} {e : Handle} {buf : BitVec 64} {k : Nat} {old : List (BitVec 32)} {lo : BitVec 64}
    (hlo : lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ X86WP.Heap.pointsToWords32 buf old) ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 st img) (hlive : (st.viewE? e).isSome) (hdi : s.regs.rdi.toBitVec.toNat = e)
    (hsi : s.regs.rsi.toBitVec = buf) (hdx : s.regs.rdx.toBitVec.toNat = k) (hk : Red.numArgsS st e 0 = some k)
    (hold : old.length = k) (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64)
    (hacc : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hwr : WrOK buf (4 * k))
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS st e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ X86WP.Heap.pointsToWords32 buf (args.map (BitVec.ofNat 32))) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsplit := memRegion_split_below (lo := lo) (r := s.regs.rsp.toBitVec) (n := 8) hlo
  refine fill_call (F := memRegion lo (s.regs.rsp.toBitVec.toNat - 8 - lo.toNat) ∗ F) htgt hfill ?_ hal hdf hok
    hlive hdi hsi hdx hk hold hbuf hacc hwr hstk ?_
  · refine entails_trans hmem ?_
    rw [hsplit]; xent
  · intro s' args hargs
    refine wpS_conseq (fun m hm => SepProp.Satisfies.mono ?_ hm) (hret s' args hargs)
    rw [hsplit]; xent

/-! ## `inst_rev_range_m`'s model over the whole range -/

/-- The shared form's model (`Red.instRevRange` over the whole range, `d = 0`) is M3a's `instListRevH`: by the
definitions (`instRev` is `instRevRange` from 0 to the array's size). -/
theorem pt_range_model (e : Handle) (top : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    Red.instRevRangeF2 e (RangeA.args ⟨e, top, vs.map (BitVec.ofNat 32), 0⟩) 0
        (vs.map (BitVec.ofNat 32)).length 0 = instListRevHF2 e vs.toArray 0 := by
  delta RangeA.args
  dsimp only
  simp only [ConLecheX86.Prove.F7.Infer.Body.Proj.pt_map_toNat_ofNat32 h32, List.length_map]
  have : vs.length = vs.toArray.size := (List.size_toArray (as := vs)).symm
  rw [this]
  rfl

section Ptype

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxRecDepth 100000 in
/-- **The block `infer_body__ptype`**: from `PtypePre` / `RetMem` every run reaches `infer_body__ret`'s cut or a
give-up. -/
theorem r_ptail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (ndr : Nat) (hndr : ndr + 8 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (te b nk pe : Nat) (x4 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ4 : RState) (φ4 : Nat) :
    (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ptype te b nk pe x4 σ4 φ4) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, hr13, hr9, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hrep4, hgeo4, hacc4, hext4, hφ4, hext4_pk, ⟨sn, fi, hv4⟩, hlte, hltb, hltpe, hnk, hcont⟩ := hpre
  delta RetMem at hmem ⊢
  simp only [kcells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep4.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hcs : cStackSlack = 1048576 := rfl
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, -, hte32⟩ := live_facts' hok hlte
  have hnk32 : nk < 2 ^ 32 := by
    have := ConLecheX86.Prove.F7.Infer.Body.Proj.numArgsS_le _ _ _ hnk
    omega
  have hwB : WrOK s.regs.r15.toBitVec (4 * x4.img.us.length) := h15' ▸ hacc4.1.2.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ hacc4.1.1
  obtain ⟨-, -, -, hb32⟩ := live_facts' hok hltb
  obtain ⟨-, -, -, hpe32⟩ := live_facts' hok hltpe
  have hli : LiveE σ4.store y.a.i := by show (σ4.store.viewE? y.a.i).isSome = true; rw [hv4]; rfl
  obtain ⟨-, hi3, -, hai32⟩ := live_facts' hok hli
  have hbxN : s.regs.rbx.toBitVec.toNat + 8 ≤ x4.img.us.length := by
    obtain ⟨-, h8, -⟩ := view_spanW hok hv4 8 rfl
    omega
  have hfo : u64At x4.img.us (y.a.i + 2) = pack sn pe := (fields_of_view hok.arena hv4).1
  obtain ⟨hsni, -, -, -⟩ := proj_kids hok.wf hv4
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsni hai32
  rw [← hsp, ← h15', ← h14', ConLecheX86.Prove.F7.Infer.Body.Proj.pt_knotWords_eq]
  xrun hk
  case ht => xgive ConLecheX86.Prove.Exit.GiveUp.exhausted
  case ht => xgive ConLecheX86.Prove.Exit.GiveUp.exhausted
  rename_i hb1 hb2
  rw [ConLecheX86.Prove.F7.Infer.Body.Proj.pt_mask_eq s.regs.r9.toBitVec hr9 hnk32] at hb2 ⊢
  have hlimN : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := Nat.le_of_not_lt (of_decide_eq_false hb1)
  have hnd4 : 4 * nk + 4 ≤ (4 * nk + 19) / 16 * 16 := by omega
  have hnd16 : (4 * nk + 19) / 16 * 16 % 16 = 0 := by omega
  have hndN : (4 * nk + 19) / 16 * 16 ≤ s.regs.rsp.toBitVec.toNat - y.lim.toNat := by
    have h2 := Nat.le_of_not_lt (of_decide_eq_false hb2)
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h2
    omega
  generalize hnd : (4 * nk + 19) / 16 * 16 = nd at *
  rw [memRegion_split_below (n := nd) (by omega)]
  generalize hspv : s.regs.rsp.toBitVec - BitVec.ofNat 64 nd = sp at *
  have hspN' : sp.toNat = s.regs.rsp.toBitVec.toNat - nd := by
    rw [← hspv]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [show s.regs.rsp.toBitVec.toNat - nd - y.lo.toNat = sp.toNat - y.lo.toNat by omega,
    ConLecheX86.Prove.F7.Infer.Body.Proj.pt_buf_split sp s.regs.r9.toBitVec hr9 hnd4 (by omega)]
  have hwbuf : WrOK sp (4 * nk) := harea.2.2.within (by simp only [BitVec.toNat_sub]; omega)
  have hwcell : WrOK (sp + s.regs.r9.toBitVec * 4#64) 4 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr9]; omega)
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono (by xent) hm)
    (ConLecheX86.Prove.F7.Infer.Body.Proj.pt_wpS_open_words (a := sp) (k := nk) (by omega) fun old hold => ?_)
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono (by xent) hm)
    (ConLecheX86.Prove.F7.Infer.Body.Proj.pt_wpS_open_cell (a := sp + s.regs.r9.toBitVec * 4#64) fun v0 => ?_)
  refine pt_fill_call2 X86WP.tgt_label hsf (lo := y.lo) (old := old) (k := nk) (buf := sp) (st := σ4.store)
    (img := x4.img) (e := te) ?_ (by xent) ?_ (by first | rfl | exact hdf) hok hlte (zx32 hbp hte32) rfl hr9 hnk
    hold (by omega) (RdOK.within_wr hwB (by simp)) hwbuf ?_ ?_
  · show y.lo.toNat + 8 ≤ sp.toNat
    omega
  · show sp.toNat % 16 = 0
    omega
  · show StackAt 0 (sp - 8)
    refine ⟨RdOK.within_wr harea.2.2 ?_, harea.2.2.within ?_⟩
    all_goals simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    all_goals omega
  intro s2 args hargs
  obtain ⟨l0, hl0, hll0⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.appArgs_of_numArgs _ _ _ [] hnk
  rw [hargs] at hl0
  cases hl0
  have hlenA : args.length = nk := by simpa using hll0
  have hlargs : ∀ a ∈ args, LiveE σ4.store a := appArgs_live hok.wf te [] args hargs (by simp)
  have h32a : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (hlargs a ha).lt32 hok.wf
  have hV : x4.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 pe := by
    rw [hbx]
    exact (u64At_pack hfo hsn32 hpe32).2
  have hlap : ∀ a ∈ args ++ [pe], LiveE σ4.store a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hlargs a ha
    · rw [List.mem_singleton.1 ha]; exact hltpe
  have h32ap : ∀ a ∈ args ++ [pe], a < 2 ^ 32 := fun a ha => (hlap a ha).lt32 hok.wf
  have hrA : s.regs.r9.toBitVec.toNat = args.length := hr9.trans hlenA.symm
  xrun hk
  rw [hV]
  xcallK2 hrr with (⟨y.S, y.B, y.fe, x4, σ4, φ4, y.e, y.lo, y.lim,
      (⟨b, sp + s.regs.r9.toBitVec * 4#64 + 4#64, (args ++ [pe]).map (BitVec.ofNat 32), 0⟩ : RangeA)⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    delta KAt
    simp only [kcells_eq, ConLecheX86.Prove.F7.Infer.Body.Proj.pt_xcells b sp s.regs.r9.toBitVec args pe hrA, ConLecheX86.Prove.F7.Infer.Body.Proj.pt_knotWords_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨zx32 hr13 hb32, rfl, ?_, rfl, ?_, ConLecheX86.Prove.F7.Infer.Body.Proj.pt_dec_of_live hok.wf hltb,
      ConLecheX86.Prove.F7.Infer.Body.Proj.pt_dec_of_live32 hok.wf hlap h32ap⟩
    · show (s.regs.r9.toBitVec + 1#64).toNat = ((args ++ [pe]).map (BitVec.ofNat 32)).length
      simp only [List.length_map, List.length_append, List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat,
        hrA]
      omega
    · show 4 * ((args ++ [pe]).map (BitVec.ofNat 32)).length ≤ (sp + s.regs.r9.toBitVec * 4#64 + 4#64).toNat
      simp only [List.length_map, List.length_append, List.length_singleton, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_ofNat, hrA]
      omega
  case hrep => exact hrep4
  case hn => exact Nat.le_trans hφ4 hφt
  case htop => exact Nat.le_trans hφ4 hφt
  case hlo => exact hslack
  case hneed =>
    show y.lo.toNat + ndr + 8 ≤ sp.toNat
    omega
  case hacc => exact hacc4
  case hxacc =>
    show RdOK _ (4 * ((args ++ [pe]).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr harea.2.2 ?_
    simp only [List.length_map, List.length_append, List.length_singleton, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, hrA]
    omega
  case harea =>
    show StackArea y.lo (sp - 8#64)
    exact ConLecheX86.Prove.F7.Infer.Body.Proj.pt_area_in harea (by rw [ConLecheX86.Prove.F7.Infer.Body.Proj.pt_sub_toNat (by omega)]; omega) (by rw [ConLecheX86.Prove.F7.Infer.Body.Proj.pt_sub_toNat (by omega)]; omega)
  case hal =>
    show sp.toNat % 16 = 0
    omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.Infer.Body.Proj.end_any hm' (by xent))))
  case hret =>
    intro s3 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    delta KAt
    simp only [kcells_eq, ConLecheX86.Prove.F7.Infer.Body.Proj.pt_xcells b sp s.regs.r9.toBitVec args pe hrA]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hm1' : Red.instRevRangeF2 b
        (RangeA.args ⟨b, sp + s.regs.r9.toBitVec * 4#64 + 4#64, (args ++ [pe]).map (BitVec.ofNat 32), 0⟩) 0
        ((args ++ [pe]).map (BitVec.ofNat 32)).length 0 σ4 = .ok (v1, σ1) := hm1
    rw [pt_range_model b _ h32ap] at hm1'
    have hmod : instListRevHF2 b (args.toArray.push pe) 0 σ4 = .ok (v1, σ1) := by
      rw [show args.toArray.push pe = (args ++ [pe]).toArray from Array.ext' (by simp)]
      exact hm1'
    xrun hk
    have htnd : (t.regs.rsp.toBitVec - 88#64).toNat = sp.toNat + nd := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xcut (.ret v1 σ1 x1 φ1)
    case pre =>
      refine ⟨?_, by first | rfl | exact hdf, hkept, h14, h15, hax1,
        ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hcont args hargs v1 σ1 hmod, hlv1, hrep1,
        hgeo4.trans hgeo1, hext4.trans hext1, Nat.le_trans hφ1 hφ4, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext1 hext4_pk hext1_pk)⟩
      show BitVec.ofNat 64 nd + sp = t.regs.rsp.toBitVec - 88#64
      apply BitVec.eq_of_toNat_eq
      rw [htnd, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    case mem =>
      have ff := ConLecheX86.Prove.F7.Infer.Body.Proj.pt_buf_free (lo := y.lo) (sp := sp) (r := s.regs.r9.toBitVec) (nd := nd)
        (args.map (BitVec.ofNat 32)) (BitVec.ofNat 32 pe) (by rw [List.length_map]; exact hlenA) hr9 hnd4
        (by omega) (by omega)
      delta RetMem
      simp only [kcells_eq]
      rw [← h15', ← h14', htnd]
      exact SepProp.Satisfies.mono (entails_trans (by xent) (entails_trans (sepConj_mono_left ff) (by xent))) hm

end Ptype

end ConLecheX86.F2.Prove.F7.Infer.Body.Proj
