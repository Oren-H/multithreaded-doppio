import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Prove.F1.Gap.Buf
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.Prove.F1.PaNStr
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaNStr (regs buf bufAcc Cut regs_str)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaNStr

def b0 : Program := ⸨prog|
pa_nstr:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rbx
  pushq %rdi
  subq $8, %rsp
  movq 1024(%r14), %r10
  cmpq %rax, %rsi
  jae cl_reject
  movl (%r10,%rsi,4), %ebx
  testl %ebx, %ebx
  je cl_reject
  movq 8(%rsp), %rdi
  cmpl $0, (%r10,%rdi,4)
  jne cl_reject
  movq %rdx, %rdi
  movq %rcx, %rsi
  callq st_intern_str
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_nstr
  addq $8, %rsp
  popq %rcx
  popq %rbx
  movq 1024(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq 1048(%r14), %rcx
  jne pa_gap
  addq $1, 1048(%r14)
  retq⸩

abbrev code : Program := b0

variable [XHost]

/-- **The contract of `pa_nstr`**: `nameEntryMkF2` on a `str` record, whose bytes lie in the caller's buffer. -/
abbrev paNStrG (V : Tables2) : Contract (GArgs V NameRec) := applyBG V .name nameEntryMkF2 regs buf buf bufAcc

def cuts (V : Tables2) (dg : Nat) (x : GArgs V NameRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_nstr"
  pre
    | .entry => fun s => s = { t with dmem := s.dmem } ∧ s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paNStrG V).args x s ∧ (paNStrG V).acc x s ∧ StackAt (dg + 32) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗ ((paNStrG V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
/-- The grant of `dg + 32` bytes: three pushed words, the call's return slot, the callee's grant. -/
theorem grant3 (r : BitVec 64) (dg : Nat) (hd : dg + 32 < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 (dg + 32)) (dg + 32) =
    memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 dg) dg))) := by
  have h1 := grant_pad_call r (dg + 16) (by lia)
  have h2 := grant_pad_call (r - 16#64) dg (by lia)
  rw [show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 16#64 - 16#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show dg + 32 = dg + 16 + 16 by lia, h1, h2]

theorem slots {dg : Nat} {r : BitVec 64} (h : StackAt (dg + 32) r) (hdg : dg + 32 < 2 ^ 64) : WrOK (r - 24#64) 24 := by
  refine h.2.within ?_
  have e : r - 24#64 - (r - BitVec.ofNat 64 (dg + 32)) = BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

theorem StackAt.call32 {dg : Nat} {r : BitVec 64} (h : StackAt (dg + 32) r) (hdg : dg + 32 < 2 ^ 64) : StackAt dg (r - 32#64) := by
  have h1 := StackAt.call16 (d := dg + 16) (r := r) h (by lia)
  have h2 := StackAt.call16 (d := dg) (r := r - 16#64) h1 (by lia)
  rwa [show r - 16#64 - 16#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 32 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets dg (Kraken.Labels.label! "st_mk_nstr"))
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V NameRec) {q : Nat} {xs : String} (hx : x.r = .str q xs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paNStrG V).Outcome (dg + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam, hba⟩, hstk⟩ := hpre
  have hsp : s.regs = t.regs := by rw [hst]
  have hkept : Kept t s := by rw [hst]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hst
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  rw [hx] at hrg hba
  simp only [regs] at hrg
  simp only [bufAcc] at hba
  have hlen := hok.nm.len
  have hcap := hok.cap
  have hbuf : buf x.r t.noMem = (s.regs.rdx.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) := by rw [hx, hsp]; rfl
  have hwS := slots hstk hdg
  have hw1 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwS.within (by rw [show s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - 24#64) = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hw2 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwS.within (by rw [show s.regs.rsp.toBitVec - 16#64 - (s.regs.rsp.toBitVec - 24#64) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  generalize hT : (paNStrG V).Outcome (dg + 32) x R ra t = T
  simp only [paNStrG, applyBG, IdCells, GCells, hbuf]
  rw [← hsp, grant3 _ _ hdg]
  xrun hk
  rotate_left 2
  · rename_i a1 a2
    have hic := ult_cap hcap a1
    have huc := ult_cap hcap a2
    have hi : s.regs.rdi.toBitVec.toNat < x.ids.nm.cells.length := Nat.lt_of_lt_of_le hic hlen
    have hu : s.regs.rsi.toBitVec.toNat < x.ids.nm.cells.length := Nat.lt_of_lt_of_le huc hlen
    xrun hk
    rotate_left 2
    · rename_i a3 a4
      have ju := idx_of_cap (a := s.regs.rsi.toBitVec) hcap huc
      have ji := idx_of_cap (a := s.regs.rdi.toBitVec) hcap hic
      rw [ju] at a3 ⊢
      rw [ji] at a4 ⊢
      rw [hdi] at a4 hi
      have hne : x.ids.nm.cells.getD s.regs.rsi.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using a3
      have hlk := hok.nm.look hne
      obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (hok.nm.look_mem hne))
      xcallHe (hin xs) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.internStrVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hacc => exact ⟨hsa, hva, hba⟩
      case hstk =>
        show StackAt dg (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact StackAt.call32 hstk hdg
      case hargs => exact ⟨hok.st, hvok, hrg.2⟩
      case hend =>
        intro ra' a' s' hends hm'
        subst hT
        refine Runs.done (Or.inl (bufG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans (by rw [← hsp]; rfl)) (hends.2.2.2.1.trans (by rw [← hsp]; rfl)) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2) ?_))
        repeat first | exact hm' | replace hm' := any_absorb hm'
      case hret =>
        intro s1 _
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
        simp only [afterCall] at hmk1
        obtain ⟨-, hX1, hdecS⟩ := ConLecheX86.Link.internSC2_spec hok.st.wf hmk1
        have hdecS' : (st1.decodeS s1.regs.rax.toBitVec.toNat).isSome := by rw [hdecS]; rfl
        have hs32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeS hok1 hdecS'
        have hr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt (by lia)]
        xrun hk
        xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkNStrVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hacc => exact ⟨StoreAcc2.of_grow hsa hgr1, hva1, trivial⟩
        case hstk =>
          show StackAt dg (s.regs.rsp.toBitVec - 24#64 - 8)
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact StackAt.call32 hstk hdg
        case hargs =>
          refine ⟨hok1, hvok1, ?_, ?_⟩
          · simp only [callEntry, Reg64s.get64, Reg64s.set64]
            rw [zext_word, ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl
          · simp only [callEntry, Reg64s.get64, Reg64s.set64]
            rw [hr1]
            exact hdecS'
        case hend =>
          intro ra' a' s' hends hm'
          subst hT
          refine Runs.done (Or.inl (bufG_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans (by rw [← hsp]; rfl)) (hends.2.2.2.1.trans (by rw [← hsp]; rfl)) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2) ?_))
          repeat first | exact hm' | replace hm' := any_absorb hm'
        case hret =>
          intro s2 _
          refine wpS_open3 (fun st' img' vi' hφ => ?_)
          obtain ⟨hmk2, hok', hvok', hva', hgr2, -⟩ := hφ
          simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
          xstep 3
          rw [zext_word, hr1] at hmk2
          obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkNStr2_spec hok1.wf (ConLecheX86.Link.decodeN_ext hX1 hnq) hdecS hmk2
          have hgr : Grow2 x.img img' := hgr1.trans hgr2
          show wpS tailName _ _ _ _
          refine tail_endA (end_name hgap (fun _ => _)) hdg (F := buf x.r t.noMem ∗ R) (T := (cuts V dg x R ra t).Tgt T 0) (fun st h => Or.inl (hT ▸ bufG_of h)) hok hdi (hdi ▸ hic) a4 (by rw [← hsp]; exact hsa) hia (by rw [← hsp]; exact hnam) (by rw [← hsp])
            ⟨by rw [← hsp], by rw [← hsp], by rw [← hsp], by rw [← hsp], by rw [← hsp], by rw [← hsp]⟩ rfl hkept (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hstk) (hX1.trans hX2) hok' (by simp only [decs, hdec, Option.isSome_some]) (covers_name (by rw [hdec]; rfl) _) hvok'
            (by rw [← hsp]; exact hva') hgr (fun hf hn => ⟨_, _, renLine_name hf _, ?_⟩) (fun m hm => ?_)
          · rw [hx, ← hrg.1]
            exact entry_nstr hn hlk hmk1 hmk2
          · rw [hbuf, ← hsp, grant3 _ _ hdg]
            simp only [ConLecheX86.F2.Prove.F1.Gap.GCells, IdCells]
            replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
            xsep hm
    all_goals
      xend
      subst hT
      refine bufG_end ConLecheX86.Prove.Exit.GiveUp.reject (by rw [← hsp]) (by rw [← hsp]) hdf hkept ?_
      replace hm := any_frame hm
      repeat first | exact hm | replace hm := any_absorb hm
  all_goals
    xend
    subst hT
    first
      | refine bufG_end ConLecheX86.Prove.Exit.GiveUp.decline (by rw [← hsp]) (by rw [← hsp]) hdf hkept ?_
      | refine bufG_end ConLecheX86.Prove.Exit.GiveUp.reject (by rw [← hsp]) (by rw [← hsp]) hdf hkept ?_
    replace hm := any_frame hm
    repeat first | exact hm | replace hm := any_absorb hm

end ConLecheX86.F2.Prove.F1.Gap.PaNStr
