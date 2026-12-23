import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshLemmas
import ConLecheX86.M4a.WalksLink
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Kept.Fresh (kfB0 freshStore freshStore_phase freshStore_bound hot_res split16 crGo_root
  viewE_of_decodeE nodes_of_viewE any_absorb wpS_open1)

namespace ConLecheX86.F2.Prove.Kept.Fresh

def kfPhase : Program := ⸨prog|
kr_fresh__phase:
    movl (%r15,%rdi,4), %eax
    shrl $10, %eax
    andl $1, %eax
    retq⸩

def kfCode : Program := kfB0 ++ kfPhase

theorem kfCode_eq_f2 : kfCode = ConLecheX86.Text.Version14.fn.kr_fresh := by rfl

variable [XHost]

theorem freshC_pre (x : FArgs) (t : MachineData) :
    freshC.pre x t = fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.img t.regs.rsp.toBitVec := rfl

/-- The ghost of `kr_fresh`'s call of `res_walk`: the store's R set is the visited set. -/
def rwArgs (x : FArgs) : RArgs :=
  { st := x.st, vis := x.st.res, us := x.img.us, V := x.V, lN := x.st.natRes, lS := x.st.strRes, lit := x.lit,
    lim := x.lim, lo := x.lo, h := x.h }

inductive KCut | entry

def kcuts (x : FArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts KCut where
  lab | .entry => "kr_fresh"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        freshC.args x s ∧ freshC.acc x s ∧ StackOK 16 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗ (freshC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
theorem nres_valU {u : BitVec 32} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK (u.setWidth 64) v hd r) :
    (BitVec.setWidth 64 (u >>> 10 &&& 1#32)).toNat = if r then 0 else 1 := by
  have hn := h.nres
  unfold ConLecheX86.Prove.Store.fld at hn
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod] at hn ⊢
  have hw := u.isLt
  cases r
  · have : u.toNat % 18446744073709551616 / 1024 % 2 = 1 := by simpa using hn
    simp only [ite_false, Bool.false_eq_true]
    omega
  · have : ¬ (u.toNat % 18446744073709551616 / 1024 % 2 = 1) := by simpa using hn
    simp only [ite_true]
    omega

omit [XHost] in
/-- Only the R set changes: the unit invariant holds of the store with another R set. -/
private theorem wf2_res {st : Store} (hwf : st.WF2) (r : HSet) : ({ st with res := r } : Store).WF2 := by
  have hD : ∀ (x : Handle) (v : Node), ({ st with res := r } : Store).Decodes x v ↔ st.Decodes x v := by
    intro x v
    cases v <;> simp only [Store.Decodes, ConLecheX86.Link.decodeE_res, ConLecheX86.Link.decodeL_res,
      ConLecheX86.Link.decodeLs_res, ConLecheX86.Link.decodeN_res]
  exact ⟨hwf.top_two, hwf.top_le, hwf.cap_le, hwf.span, hwf.apart, hwf.parity,
    fun h ent he => (hD h ent.node).mpr (hwf.decodes h ent he), hwf.fits, hwf.hdr, hwf.index⟩

omit [XHost] in
theorem StoreImgOK2_res {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (vis : HSet)
    (us' : List (BitVec 32)) (har : ArenaOK2 { st with res := vis } us') (hfw : FreshW st img.us us') :
    StoreImgOK2 { st with res := vis } { img with us := us' } :=
  ⟨wf2_res hok.wf2 vis, har, hok.top, hok.limit, hok.tapp.congr (fun _ => rfl), hok.tlam.congr (fun _ => rfl), hok.tpi.congr (fun _ => rfl),
    hok.behind.nodes_only (fun _ => rfl) rfl hfw.1 (fun j _ hj => (hfw.2 j).resolve_right (fun h => by
      rw [hj] at h; cases h.1))⟩

omit [XHost] in
private theorem freshW_refl (st : Store) (us : List (BitVec 32)) : FreshW st us us :=
  ⟨rfl, fun _ => Or.inl rfl⟩

/-- A return: what the contract's outcome asks, from the store and image after and the memory. -/
theorem kf_ret {x : FArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hpost : freshStore x.st x.V x.h = some st' ∧ StoreImgOK2 st' img' ∧ FreshWords x.st x.img img' ∧
      st.regs.rax.toBitVec.toNat = (if st'.res.contains x.h then 0 else 1))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x img' t.regs.rsp.toBitVec ∗ R)) :
    freshC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [freshC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

theorem kf_entry {k : Nat} (hk : XInfixAt kfCode k) (hc : resWalkC.Meets 0 (Kraken.Labels.label! "res_walk"))
    (x : FArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (kcuts x R ra t).Region (freshC.Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hdi, hdec, hovl, hl0, hl1, hname, hlim⟩, ⟨hacc, harea⟩, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBw
  rw [freshC_pre]
  simp only [fCells, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := hok.arena.node x.h ent hent
  obtain ⟨hs1, hs2⟩ := hok.wf2.span x.h ent hent
  have hlen : x.img.us.length = x.st.cap := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hu := Node.units_pos ent.node
  simp only [Handle] at hs1 hs2
  have hh : x.h < x.img.us.length := by simp only [Handle]; omega
  simp only [Handle] at hh
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh32
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  xrun hk
  ·
    rename_i hz
    have hv0 : x.V.ovl = [] := hovl.mp hz
    rw [split16]
    have hsub16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    xcallHe hc with (rwArgs x) (frame := F)
    case hd => omega
    case hmem =>
      simp only [resWalkCB, rwCells, rwArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsub16, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [resWalkCB, rwArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hdi, hok.wf2, hok.arena, hname hv0, hl0, hl1, hdec, hlim, BitVec.isLt _⟩
    case hacc =>
      simp only [resWalkCB, rwArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hBw, hS, ?_⟩
      rw [hsub16]; exact harea
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsub16]
      exact harea.guard (by have := harea.1; omega)
    case hend =>
      intro ra' a' s' hends hm'
      have hg := GiveUpAt.trans (t := t) hends h14 h15 hkept
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨hg, hm'⟩))
        | replace hm' := any_absorb hm')
    case hret =>
      intro s' _
      refine wpS_open1 (fun r hφ => ?_)
      obtain ⟨b1, vis1, us1⟩ := r
      obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
      have hrax' : s'.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
      have hres' : crGo { x.st with res := {} } x.V x.st.natRes x.st.strRes {} x.h x.st.res = some (b1, vis1) :=
        hres
      have har1' : ArenaOK2 { x.st with res := vis1 } us1 := har1
      have hfw1' : FreshW x.st x.img.us us1 := hfw1
      have hroot : vis1.contains x.h = b1 := crGo_root hres'
      clear hres har1 hfw1 hrax
      simp only [rwCells, rwArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine kf_ret (st' := { x.st with res := vis1 }) (img' := { x.img with us := us1 })
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨freshStore_bound hv0 hres', StoreImgOK2_res hok vis1 us1 har1' hfw1', ⟨rfl, hfw1'⟩, ?_⟩ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec ^^^ 1#32)).toNat = _
        rw [hrax', hroot]; cases b1 <;> rfl
      · rw [hsp, h14, h15] at hm
        rw [split16]
        simp only [fCells, StoreCells2]
        xsep hm
  ·
    rename_i hz _ _ _
    have hv0 : x.V.ovl ≠ [] := fun h => by rw [← hovl] at h; rw [h] at hz; exact absurd hz (by decide)
    xend
    refine kf_ret (st' := x.st) (img' := x.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨freshStore_phase hv0, hok, ⟨rfl, freshW_refl _ _⟩, ?_⟩ ?_
    · show (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 10 &&& 1#32)).toNat = _
      rw [hdi]
      exact nres_valU hhdr
    · rw [hsp, h14, h15] at hm
      simp only [fCells, StoreCells2]
      xsep hm

theorem fresh_meets_code {k : Nat} (hk : XInfixAt kfCode k)
    (hc : resWalkC.Meets 0 (Kraken.Labels.label! "res_walk")) :
    freshC.Meets 16 (Kraken.Labels.label! "kr_fresh") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (kcuts x R ra t).runs_label (fun | .entry => kf_entry hk hc x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩ hmem

theorem kr_fresh_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.kr_fresh k)
    (hc : resWalkC.Meets 0 (Kraken.Labels.label! "res_walk")) :
    freshC.Meets 16 (Kraken.Labels.label! "kr_fresh") :=
  fresh_meets_code (kfCode_eq_f2 ▸ hk) hc

end ConLecheX86.F2.Prove.Kept.Fresh
