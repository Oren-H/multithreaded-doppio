import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.MkAppN2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Hand.Prove.F5.InlineLoops

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine
open ConLecheX86.Hand.Prove.F5.InlineLoops

namespace ConLecheX86.Hand.Prove.F5.InlineLoopsN

open ConLecheX86.F2.Prove.F5.MkAppN (Args)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.F5.MkAppN (any_absorb drop_getD mkAppNW_cons step_mkApp step_refl liveE_of_decodeE wpS_open2)

/-! ## The index counting up to zero -/

/-- The index `0 - m` as a number. -/
theorem negIdx_toNat {r : BitVec 64} {m : Nat} (h : r = 0#64 - BitVec.ofNat 64 m) (h0 : 0 < m)
    (hm : m < 2 ^ 64) : r.toNat = 2 ^ 64 - m := by
  subst h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- One step of the index: `0 - m + 1 = 0 - (m - 1)`. -/
theorem negIdx_succ {r : BitVec 64} {m : Nat} (h : r = 0#64 - BitVec.ofNat 64 m) (h0 : 0 < m)
    (hm : m < 2 ^ 64) : r + 1#64 = 0#64 - BitVec.ofNat 64 (m - 1) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The index reaches zero exactly at the last cell. -/
theorem negIdx_last {r : BitVec 64} {m : Nat} (h : r = 0#64 - BitVec.ofNat 64 m) (h0 : 0 < m)
    (hm : m < 2 ^ 64) (hz : r + 1#64 = 0#64) : m = 1 := by
  have h1 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, negIdx_toNat h h0 hm] at h1
  simp only [BitVec.toNat_ofNat] at h1
  omega

/-- The address of cell `n`: `B + 4 * rbx - A = 4 * (i0 + n)` with `B = A + 4 * (i0 + c)`, `rbx = 0 - (c - n)`. -/
theorem negIdx_addr {B r A : BitVec 64} {c n i0 : Nat} (hB : B.toNat = A.toNat + 4 * (i0 + c))
    (hr : r.toNat = 2 ^ 64 - (c - n)) (hn : n < c) (hb : 4 * (i0 + c) + A.toNat ≤ 2 ^ 64) :
    (B + r * 4#64 - A).toNat = 4 * (i0 + n) := by
  have := A.isLt
  have := hb
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [hB, hr]
  omega

/-! ## The two blocks -/

/-- The loop of `mk_app_n` under the label `L`, the cells read at `r13 + 4 * rbx`. -/
def mkBlkN13 (L : String) : Program := ⸨prog|
❰L❱:
  movl %eax, %edi
  movl (%r13,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne ❰L❱⸩

/-- The loop of `mk_app_n` under the label `L`, the cells read at `rbp + 4 * rbx`. -/
def mkBlkNbp (L : String) : Program := ⸨prog|
❰L❱:
  movl %eax, %edi
  movl (%rbp,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne ❰L❱⸩

variable [XHost]

/-! ## The variant with the base in `r13` -/

/-- The cut table: `InlineLoops.mkCuts` with the buffer at `A`, the base `r13 = A + 4 * (i0 + |cs|)` and the
index `rbx = 0 - (|cs| - n)`. -/
def mkCuts13 (L : String) (V : Tables2) (dg : Nat) (x : Args V) (f0 i0 : Nat) (A : BitVec 64)
    (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData) : Cuts MkCut where
  lab _ := L
  pre
    | .loop st img n => fun s => KeptMk t0 s ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 (x.cs.length - n) ∧
        t0.regs.r13.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length) ∧ n < x.cs.length ∧
        (ws.drop i0).take x.cs.length = x.cs ∧ i0 + x.cs.length ≤ ws.length ∧
        4 * ws.length + A.toNat ≤ 2 ^ 64 ∧
        (st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ (∀ c ∈ x.cs, (st.decodeE c.toNat).isSome) ∧
        mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) =
          mkAppNWF2 st s.regs.rax.toBitVec.toNat ((x.cs.drop n).map (·.toNat)) ∧
        StoreImgOK2 st img ∧ V.ok st img x.vi ∧ StoreStep2 x.st st x.img img ∧ x.st.Ext st ∧
        StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img ∧ V.acc t0.regs.r14.toBitVec x.vi ∧
        RdOK A (4 * ws.length) ∧
        X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8) ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8)
  mem
    | .loop _ img _ => fun s => SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F))
  meas
    | .loop _ _ n => fun _ => x.cs.length - n

/-- Where the loop ends: the block's fall-through with `rax` the application, the store's new image, the kept
registers, `rbx = 0`; or `st_mk_app`'s give-up. -/
def mkPost13 (L : String) (k : Nat) (V : Tables2) (dg : Nat) (x : Args V) (f0 : Nat) (A : BitVec 64)
    (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + (mkBlkN13 L).length) ∧ KeptMk t0 st.data ∧
    st.data.regs.rbx.toBitVec = 0#64 ∧
    ∃ (st' : Store) (img' : StoreImg2),
      mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (st.data.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' x.vi ∧ StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧
      LiveE st' st.data.regs.rax.toBitVec.toNat ∧ StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img' ∧
      SepProp.Satisfies (memRegion (t0.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (t0.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img' ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) st.data.dmem) ∨
  (GiveUpAt t0 st.pc st.data ∧ SepProp.Satisfies (anyHeap ∗ F) st.data.dmem)

set_option maxHeartbeats 4000000 in
/-- **The region of the loop's cut** (`InlineLoops.mk_loop` for the index counting up to zero). -/
theorem mk_loop13 {L : String} {k : Nat} (hk : XInfixAt (mkBlkN13 L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData)
    (st : Store) (img : StoreImg2) (n : Nat) :
    (mkCuts13 L V dg x f0 i0 A ws F t0).Region (mkPost13 L k V dg x f0 A ws F t0) (.loop st img n) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hal, hbx, hj, hn, hws, hwl, hwb, hacc, hcd, hinv, hok, hvok,
    hss, hx0, hsa, hva, hra, hsr, hsw⟩ := hpre
  have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hacc).2
  have hcn : x.cs.getD n 0#32 ∈ x.cs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hcell : ws.getD (i0 + n) 0#32 = x.cs.getD n 0#32 := by
    rw [← hws, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn,
      List.getElem?_drop]
  have hAl := A.isLt
  have hcl : x.cs.length < 2 ^ 64 := by omega
  have hB : s.regs.r13.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length) := by rw [h13]; exact hj
  have hbxN : s.regs.rbx.toBitVec.toNat = 2 ^ 64 - (x.cs.length - n) := negIdx_toNat hbx (by omega) (by omega)
  have hoff : (s.regs.r13.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat = 4 * (i0 + n) :=
    negIdx_addr hB hbxN hn (by omega)
  xrun hk
  xcallHe hmk with (⟨st, img, s.regs.rax.toBitVec.toNat, (x.cs.getD n 0#32).toNat⟩ :
    ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [h14, h15]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img
    rw [h14, h15]; exact hsa
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega),
      hsw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega)⟩
  case hargs =>
    refine ⟨hok, hacc, hcd _ hcn, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = s.regs.rax.toBitVec.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    · show (BitVec.setWidth 64
          (ws.getD ((s.regs.r13.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat / 4) 0#32)).toNat =
        (x.cs.getD n 0#32).toNat
      rw [hoff, show 4 * (i0 + n) / 4 = i0 + n by omega, hcell, BitVec.toNat_setWidth]
      have := (x.cs.getD n 0#32).isLt
      omega
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
      hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.intro⟩, ?_⟩))
    first
      | exact hm'
      | exact any_absorb hm'
      | exact any_absorb (any_absorb hm')
      | exact any_absorb (any_absorb (any_absorb hm'))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [afterCall, MachineData.noMem] at hmk' hgr'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hacc
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hcd _ hcn)
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hstep : mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) =
        mkAppNWF2 st' s'.regs.rax.toBitVec.toNat ((x.cs.drop (n + 1)).map (·.toNat)) := by
      rw [hinv, drop_getD hn 0#32, List.map_cons, mkAppNW_cons _ hmk']
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp hss hok hmk' hgr' hx0 ⟨hacc, hcd _ hcn⟩
    xrun hk
    ·
      have hc : (s.regs.rbx.toBitVec + 1#64 == 0#64) = false := by assumption
      have hne : s.regs.rbx.toBitVec + 1#64 ≠ 0#64 := by simpa using hc
      have hlt1 : n + 1 < x.cs.length := by
        apply Classical.byContradiction
        intro hge
        apply hne
        have h1 : x.cs.length - n = 1 := by omega
        rw [hbx, h1]
        decide
      xcut (.loop st' img' (n + 1))
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.intro⟩, hal, ?_, hj, hlt1, hws, hwl, hwb, ?_, ?_, hstep,
          hok', hvok', hss', hx0.trans hX, StoreAcc2.of_grow hsa hgr', hva, hra, hsr, hsw⟩
        · show s.regs.rbx.toBitVec + 1#64 = 0#64 - BitVec.ofNat 64 (x.cs.length - (n + 1))
          rw [negIdx_succ hbx (by omega) (by omega), show x.cs.length - n - 1 = x.cs.length - (n + 1) by omega]
        · show (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome
          rw [hdec]; rfl
        · intro c hc'
          obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 (hcd c hc')
          rw [ConLecheX86.Link.decodeE_ext hX he']; rfl
      · rw [h14, h15] at hm
        xsep hm
      · show x.cs.length - (n + 1) < x.cs.length - n
        omega
    ·
      have hc : s.regs.rbx.toBitVec + 1#64 = 0#64 := by assumption
      have hlast : n + 1 = x.cs.length := by
        have := negIdx_last hbx (by omega) (by omega) hc
        omega
      refine nil_end (fun m hm => Or.inl ⟨rfl, ⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.intro⟩, hc, st', img', ?_,
        hok', hvok', hss', hx0.trans hX, ?_, StoreAcc2.of_grow hsa hgr', ?_⟩)
      · show mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st')
        rw [hstep, List.drop_eq_nil_of_le (by omega), List.map_nil]
        rfl
      · exact liveE_of_decodeE (by rw [hdec]; rfl)
      · show m ⊨ _
        rw [h14, h15] at hm
        rw [← hsp]
        xsep hm

/-- **The loop under the label `L`, from its first cell**: from `L` with the head `f0` in `rax`, the base
`r13 = A + 4 * (i0 + |cs|)`, the index `rbx = 0 - |cs|` (`cs` non-empty, the cells `ws[i0 ..]` of the buffer `ws`
at `A`), `rsp` 16-aligned with the grant `dg` and the return slot below it, every run reaches the block's
fall-through with `rax` = `mkAppNWF2 st f0 cs`'s handle and the store's new image, or `st_mk_app`'s give-up. -/
theorem mk_runs13 {L : String} {k : Nat} (hk : XInfixAt (mkBlkN13 L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData)
    {s : MachineData} (hK : KeptMk t0 s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 x.cs.length)
    (hj : t0.regs.r13.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length)) (hn : 0 < x.cs.length)
    (hws : (ws.drop i0).take x.cs.length = x.cs) (hwl : i0 + x.cs.length ≤ ws.length)
    (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : (x.st.decodeE f0).isSome)
    (hcd : ∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi)
    (hsa : StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec x.img) (hva : V.acc t0.regs.r14.toBitVec x.vi)
    (hra : RdOK A (4 * ws.length))
    (hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hm : SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec x.img ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) s.dmem) :
    Runs (Kraken.Labels.label! L) s (mkPost13 L k V dg x f0 A ws F t0) :=
  (mkCuts13 L V dg x f0 i0 A ws F t0).runs_label
    (fun | .loop st img n => mk_loop13 hk V hV dg hdg hmk x f0 i0 A ws F t0 st img n)
    (.loop x.st x.img 0) rfl
    ⟨hK, hal, by rw [Nat.sub_zero]; exact hbx, hj, hn, hws, hwl, hwb, by rw [hax]; exact hf, hcd,
      by rw [hax, List.drop_zero], hok, hvok, step_refl _ _, Store.Ext.refl _, hsa, hva, hra, hsr, hsw⟩ hm

/-- **A site of the loop** (the region's exit at `L`, the loop a block of its own): with the loop's entry facts
for every memory of the exit, the caller goes on from the fall-through (`hret`, the results named, `rbx = 0`) and
answers `st_mk_app`'s give-up (`hgu`). -/
theorem mk_exit_atN13 {L : String} {k : Nat} (hk : XInfixAt (mkBlkN13 L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) {T : MachineState → Prop}
    {s : MachineData} {M : DataMem → Prop}
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 x.cs.length)
    (hB : s.regs.r13.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length)) (hn : 0 < x.cs.length)
    (hws : (ws.drop i0).take x.cs.length = x.cs) (hwl : i0 + x.cs.length ≤ ws.length)
    (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : (x.st.decodeE f0).isSome)
    (hcd : ∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi)
    (hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img) (hva : V.acc s.regs.r14.toBitVec x.vi)
    (hra : RdOK A (4 * ws.length))
    (hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hmem : ∀ m, M m → SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) m)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2), KeptMk s s' →
      s'.regs.rbx.toBitVec = 0#64 →
      mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' x.vi → StoreStep2 x.st st' x.img img' → x.st.Ext st' →
      LiveE st' s'.regs.rax.toBitVec.toNat → StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' →
      SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) s'.dmem →
      Runs (Host.addrOf (k + (mkBlkN13 L).length)) s' T)
    (hgu : ∀ st : MachineState, GiveUpAt s st.pc st.data → SepProp.Satisfies (anyHeap ∗ F) st.data.dmem →
      Runs st.pc st.data T) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  intro m hm
  refine runs_trans (mk_runs13 hk V hV dg hdg hmk x f0 i0 A ws F s (s := { s with dmem := m })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, Kept.intro⟩ hal hbx hB hn hws hwl hwb hax hf hcd hok hvok hsa hva hra hsr
    hsw (hmem m hm)) ?_
  rintro st (⟨hpc, hK, hbx', st', img', hW, hok', hvok', hss', hext', hlv', hsa', hm'⟩ | ⟨hg, hm'⟩)
  · rw [hpc]
    exact hret st.data st' img' hK hbx' hW hok' hvok' hss' hext' hlv' hsa' hm'
  · exact hgu st hg hm'

/-! ## The variant with the base in `rbp` -/

/-- The cut table: `InlineLoops.mkCuts` with the buffer at `A`, the base `rbp = A + 4 * (i0 + |cs|)` and the
index `rbx = 0 - (|cs| - n)`. -/
def mkCutsbp (L : String) (V : Tables2) (dg : Nat) (x : Args V) (f0 i0 : Nat) (A : BitVec 64)
    (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData) : Cuts MkCut where
  lab _ := L
  pre
    | .loop st img n => fun s => KeptMk t0 s ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 (x.cs.length - n) ∧
        t0.regs.rbp.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length) ∧ n < x.cs.length ∧
        (ws.drop i0).take x.cs.length = x.cs ∧ i0 + x.cs.length ≤ ws.length ∧
        4 * ws.length + A.toNat ≤ 2 ^ 64 ∧
        (st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ (∀ c ∈ x.cs, (st.decodeE c.toNat).isSome) ∧
        mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) =
          mkAppNWF2 st s.regs.rax.toBitVec.toNat ((x.cs.drop n).map (·.toNat)) ∧
        StoreImgOK2 st img ∧ V.ok st img x.vi ∧ StoreStep2 x.st st x.img img ∧ x.st.Ext st ∧
        StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img ∧ V.acc t0.regs.r14.toBitVec x.vi ∧
        RdOK A (4 * ws.length) ∧
        X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8) ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8)
  mem
    | .loop _ img _ => fun s => SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F))
  meas
    | .loop _ _ n => fun _ => x.cs.length - n

/-- Where the loop ends: the block's fall-through with `rax` the application, the store's new image, the kept
registers, `rbx = 0`; or `st_mk_app`'s give-up. -/
def mkPostbp (L : String) (k : Nat) (V : Tables2) (dg : Nat) (x : Args V) (f0 : Nat) (A : BitVec 64)
    (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + (mkBlkNbp L).length) ∧ KeptMk t0 st.data ∧
    st.data.regs.rbx.toBitVec = 0#64 ∧
    ∃ (st' : Store) (img' : StoreImg2),
      mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (st.data.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' x.vi ∧ StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧
      LiveE st' st.data.regs.rax.toBitVec.toNat ∧ StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img' ∧
      SepProp.Satisfies (memRegion (t0.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (t0.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec img' ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) st.data.dmem) ∨
  (GiveUpAt t0 st.pc st.data ∧ SepProp.Satisfies (anyHeap ∗ F) st.data.dmem)

set_option maxHeartbeats 4000000 in
/-- **The region of the loop's cut** (`InlineLoops.mk_loop` for the index counting up to zero). -/
theorem mk_loopbp {L : String} {k : Nat} (hk : XInfixAt (mkBlkNbp L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData)
    (st : Store) (img : StoreImg2) (n : Nat) :
    (mkCutsbp L V dg x f0 i0 A ws F t0).Region (mkPostbp L k V dg x f0 A ws F t0) (.loop st img n) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hal, hbx, hj, hn, hws, hwl, hwb, hacc, hcd, hinv, hok, hvok,
    hss, hx0, hsa, hva, hra, hsr, hsw⟩ := hpre
  have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hacc).2
  have hcn : x.cs.getD n 0#32 ∈ x.cs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hcell : ws.getD (i0 + n) 0#32 = x.cs.getD n 0#32 := by
    rw [← hws, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn,
      List.getElem?_drop]
  have hAl := A.isLt
  have hcl : x.cs.length < 2 ^ 64 := by omega
  have hB : s.regs.rbp.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length) := by rw [hbp]; exact hj
  have hbxN : s.regs.rbx.toBitVec.toNat = 2 ^ 64 - (x.cs.length - n) := negIdx_toNat hbx (by omega) (by omega)
  have hoff : (s.regs.rbp.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat = 4 * (i0 + n) :=
    negIdx_addr hB hbxN hn (by omega)
  xrun hk
  xcallHe hmk with (⟨st, img, s.regs.rax.toBitVec.toNat, (x.cs.getD n 0#32).toNat⟩ :
    ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [h14, h15]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img
    rw [h14, h15]; exact hsa
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega),
      hsw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega)⟩
  case hargs =>
    refine ⟨hok, hacc, hcd _ hcn, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = s.regs.rax.toBitVec.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    · show (BitVec.setWidth 64
          (ws.getD ((s.regs.rbp.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat / 4) 0#32)).toNat =
        (x.cs.getD n 0#32).toNat
      rw [hoff, show 4 * (i0 + n) / 4 = i0 + n by omega, hcell, BitVec.toNat_setWidth]
      have := (x.cs.getD n 0#32).isLt
      omega
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
      hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.intro⟩, ?_⟩))
    first
      | exact hm'
      | exact any_absorb hm'
      | exact any_absorb (any_absorb hm')
      | exact any_absorb (any_absorb (any_absorb hm'))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [afterCall, MachineData.noMem] at hmk' hgr'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hacc
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hcd _ hcn)
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hstep : mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) =
        mkAppNWF2 st' s'.regs.rax.toBitVec.toNat ((x.cs.drop (n + 1)).map (·.toNat)) := by
      rw [hinv, drop_getD hn 0#32, List.map_cons, mkAppNW_cons _ hmk']
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp hss hok hmk' hgr' hx0 ⟨hacc, hcd _ hcn⟩
    xrun hk
    ·
      have hc : (s.regs.rbx.toBitVec + 1#64 == 0#64) = false := by assumption
      have hne : s.regs.rbx.toBitVec + 1#64 ≠ 0#64 := by simpa using hc
      have hlt1 : n + 1 < x.cs.length := by
        apply Classical.byContradiction
        intro hge
        apply hne
        have h1 : x.cs.length - n = 1 := by omega
        rw [hbx, h1]
        decide
      xcut (.loop st' img' (n + 1))
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.intro⟩, hal, ?_, hj, hlt1, hws, hwl, hwb, ?_, ?_, hstep,
          hok', hvok', hss', hx0.trans hX, StoreAcc2.of_grow hsa hgr', hva, hra, hsr, hsw⟩
        · show s.regs.rbx.toBitVec + 1#64 = 0#64 - BitVec.ofNat 64 (x.cs.length - (n + 1))
          rw [negIdx_succ hbx (by omega) (by omega), show x.cs.length - n - 1 = x.cs.length - (n + 1) by omega]
        · show (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome
          rw [hdec]; rfl
        · intro c hc'
          obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 (hcd c hc')
          rw [ConLecheX86.Link.decodeE_ext hX he']; rfl
      · rw [h14, h15] at hm
        xsep hm
      · show x.cs.length - (n + 1) < x.cs.length - n
        omega
    ·
      have hc : s.regs.rbx.toBitVec + 1#64 = 0#64 := by assumption
      have hlast : n + 1 = x.cs.length := by
        have := negIdx_last hbx (by omega) (by omega) hc
        omega
      refine nil_end (fun m hm => Or.inl ⟨rfl, ⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.intro⟩, hc, st', img', ?_,
        hok', hvok', hss', hx0.trans hX, ?_, StoreAcc2.of_grow hsa hgr', ?_⟩)
      · show mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st')
        rw [hstep, List.drop_eq_nil_of_le (by omega), List.map_nil]
        rfl
      · exact liveE_of_decodeE (by rw [hdec]; rfl)
      · show m ⊨ _
        rw [h14, h15] at hm
        rw [← hsp]
        xsep hm

/-- **The loop under the label `L`, from its first cell**: from `L` with the head `f0` in `rax`, the base
`rbp = A + 4 * (i0 + |cs|)`, the index `rbx = 0 - |cs|` (`cs` non-empty, the cells `ws[i0 ..]` of the buffer `ws`
at `A`), `rsp` 16-aligned with the grant `dg` and the return slot below it, every run reaches the block's
fall-through with `rax` = `mkAppNWF2 st f0 cs`'s handle and the store's new image, or `st_mk_app`'s give-up. -/
theorem mk_runsbp {L : String} {k : Nat} (hk : XInfixAt (mkBlkNbp L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) (t0 : MachineData)
    {s : MachineData} (hK : KeptMk t0 s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 x.cs.length)
    (hj : t0.regs.rbp.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length)) (hn : 0 < x.cs.length)
    (hws : (ws.drop i0).take x.cs.length = x.cs) (hwl : i0 + x.cs.length ≤ ws.length)
    (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : (x.st.decodeE f0).isSome)
    (hcd : ∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi)
    (hsa : StoreAcc2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec x.img) (hva : V.acc t0.regs.r14.toBitVec x.vi)
    (hra : RdOK A (4 * ws.length))
    (hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hm : SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t0.regs.r15.toBitVec t0.regs.r14.toBitVec x.img ∗ V.cells t0.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) s.dmem) :
    Runs (Kraken.Labels.label! L) s (mkPostbp L k V dg x f0 A ws F t0) :=
  (mkCutsbp L V dg x f0 i0 A ws F t0).runs_label
    (fun | .loop st img n => mk_loopbp hk V hV dg hdg hmk x f0 i0 A ws F t0 st img n)
    (.loop x.st x.img 0) rfl
    ⟨hK, hal, by rw [Nat.sub_zero]; exact hbx, hj, hn, hws, hwl, hwb, by rw [hax]; exact hf, hcd,
      by rw [hax, List.drop_zero], hok, hvok, step_refl _ _, Store.Ext.refl _, hsa, hva, hra, hsr, hsw⟩ hm

/-- **A site of the loop** (the region's exit at `L`, the loop a block of its own): with the loop's entry facts
for every memory of the exit, the caller goes on from the fall-through (`hret`, the results named, `rbx = 0`) and
answers `st_mk_app`'s give-up (`hgu`). -/
theorem mk_exit_atNbp {L : String} {k : Nat} (hk : XInfixAt (mkBlkNbp L) k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (f0 i0 : Nat) (A : BitVec 64) (ws : List (BitVec 32)) (F : SepProp) {T : MachineState → Prop}
    {s : MachineData} {M : DataMem → Prop}
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 x.cs.length)
    (hB : s.regs.rbp.toBitVec.toNat = A.toNat + 4 * (i0 + x.cs.length)) (hn : 0 < x.cs.length)
    (hws : (ws.drop i0).take x.cs.length = x.cs) (hwl : i0 + x.cs.length ≤ ws.length)
    (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : (x.st.decodeE f0).isSome)
    (hcd : ∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi)
    (hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img) (hva : V.acc s.regs.r14.toBitVec x.vi)
    (hra : RdOK A (4 * ws.length))
    (hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 8))
    (hmem : ∀ m, M m → SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) m)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2), KeptMk s s' →
      s'.regs.rbx.toBitVec = 0#64 →
      mkAppNWF2 x.st f0 (x.cs.map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' x.vi → StoreStep2 x.st st' x.img img' → x.st.Ext st' →
      LiveE st' s'.regs.rax.toBitVec.toNat → StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' →
      SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          X86WP.Heap.pointsToWords32 A ws) ∗ F)) s'.dmem →
      Runs (Host.addrOf (k + (mkBlkNbp L).length)) s' T)
    (hgu : ∀ st : MachineState, GiveUpAt s st.pc st.data → SepProp.Satisfies (anyHeap ∗ F) st.data.dmem →
      Runs st.pc st.data T) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  intro m hm
  refine runs_trans (mk_runsbp hk V hV dg hdg hmk x f0 i0 A ws F s (s := { s with dmem := m })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdf, Kept.intro⟩ hal hbx hB hn hws hwl hwb hax hf hcd hok hvok hsa hva hra hsr
    hsw (hmem m hm)) ?_
  rintro st (⟨hpc, hK, hbx', st', img', hW, hok', hvok', hss', hext', hlv', hsa', hm'⟩ | ⟨hg, hm'⟩)
  · rw [hpc]
    exact hret st.data st' img' hK hbx' hW hok' hvok' hss' hext' hlv' hsa' hm'
  · exact hgu st hg hm'

end ConLecheX86.Hand.Prove.F5.InlineLoopsN
