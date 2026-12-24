import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-! ## A call of a maker in the `mkVC V` form, the caller's room in one piece -/

omit [XHost] in
theorem bv_sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem bv_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := bv_sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
theorem args_get' {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
theorem arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

/-- **A call of a maker `mkVC V need model fw`** (reservation `dm`; any cache words `fw`) with the room `D` below the stack pointer in
one piece: the maker's post opened. -/
theorem vc_call_room {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {dm : Nat} {e : Int64}
    (hc : (mkVC2 V need model fw).Meets dm e) {D : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {vi : V.Img} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hroom : 8 + dm ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ V.cells s.regs.r14.toBitVec vi ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : StoreImgOK2 st img ∧ V.ok st img vi ∧ need st img (callEntry s 0).noMem)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∧ V.acc s.regs.r14.toBitVec vi)
    (hstk : StackAt dm (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img),
      model st (callEntry s 0).noMem = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' →
      V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := (⟨st, img, vi⟩ : MkArgs2 V)) (D := D) (F := F) htgt hc hroom hD ?_ hal hdf hargs ?_ ?_
    ⟨hacc.1, hacc.2, trivial⟩ hstk
  · refine Entails.trans hmem (sepConj_mono_right ?_)
    show _ ⊢ (StoreCells2 _ _ img ∗ V.cells _ vi ∗ emp) ∗ F
    rw [sepConj_emp, sepConj_assoc]
    exact Entails.refl _
  · intro s' _
    refine bv_wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, -⟩ := hφ
    have := hret s' st' img' vi' hrun hok' hvok' hva' hgr
    rw [sepConj_emp, sepConj_assoc]
    exact this
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## The walk again at the prefix `j` (go_m), three words pushed -/

/-- The arguments of the walk again on the argument `w` (value `E`) at the prefix `j` and the depth `d`: the cell
3840 holds `kd48 j d` at the callee's entry (`movq %rcx, %r8; shlq $48, %r8; movq %rbp, %r9; shlq $32, %r9;
orq %r9, %r8; movq %r8, 3840(%r14)` before the call). -/
def reArgs {V : Tables2} (x : GoMArgs V) (j d : Nat) (E : Expr) : GoMArgs V :=
  { x with k := j, E := E, mi := true, c48 := kd48 j d }

theorem re_args {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {j d : Nat}
    {E : Expr} (hx : (goMC V dm true dd).args x t) (hlp : x.q.on = true → E.hasLevelParam = false) (hj : j ≤ x.vs.length) (hj0 : 0 < j) (hj16 : j < 2 ^ 16)
    (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : x.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut x.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (hd : t'.regs.rbp.toBitVec.toNat = d) (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (reArgs x j d E) t' := by
  obtain ⟨hok, hvok, hAD, -, -, -, htop, -, -, -, -, hwl, hwb, hmi1, hmi2, hsl, hlim, -, hr13, hr⟩ := hx
  exact ⟨hok, hvok, hAD, hj, fun _ => KOK.of_small hj0 hj16, fun _ => by subst hd; rfl, htop, hdi, hdec, hsi, hcut, hwl, hwb,
    fun _ => rfl, fun _ => hmi2 (hmi1 rfl), hsl, hlim, hrsp, fun _ => by rw [h13]; exact hr13 rfl,
    RestOK.at hr hAD (Ext.refl _) hlp⟩

theorem re_acc {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData} {j d : Nat}
    {E : Expr} (hx : (goMC V dm true dd).acc x t) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (reArgs x j d E) t' := by
  obtain ⟨hsa, hva, hw, hr⟩ := hx
  refine ⟨?_, ?_, hw, hr⟩
  · show StoreAcc2 t'.regs.r15.toBitVec t'.regs.r14.toBitVec x.img
    rw [h14, h15]; exact hsa
  · show V.acc t'.regs.r14.toBitVec x.vi
    rw [h14]; exact hva

omit [XHost] in
/-- The stage after the walk again (from the entry's store). -/
theorem StOK.re {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {j w d r : Nat} {E : Expr} {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hok : StoreImgOK2 x.st x.img) (hAD : ArgsDec x.st x.args x.As) (hjn : j ≤ x.vs.length) (hdl : d < satLbr)
    (hcut : lbrCut x.st w d = false) (hdec : x.st.decodeE w = some E)
    (hrun : instRevGoF2 memoNever x.args x.vs.length j w d { st := x.st } = some (r, { st := st' }))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi') (hgr : Grow2 x.img img')
    (hwl' : ws'.length = aWords) (hm' : MemoInv x.q x.args x.vs.length st' x.gen ws') (hsl' : StampsLe x.gen ws') :
    StOK x S ⟨st', img', vi', x.gen, ws'⟩ := by
  obtain ⟨-, hx, hargs', -⟩ := run_spec (args_size x ▸ Nat.le_refl _) hjn hdl hcut hok.wf hAD hdec hrun
  exact ⟨hok', hvok', hva', hgr, hwl', hm', hsl', hx, hargs'⟩

omit [XHost] in
/-- A region of 8 bytes `j - 8` below the top on the grant up to `j` below the top: the grant up to `j - 8`. -/
theorem room_up_region {r : BitVec 64} {dd j : Nat} (h8 : 8 ≤ j) (hj : j ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - j) ∗ memRegion (r - BitVec.ofNat 64 j) 8 ⊢
      memRegion (r - BitVec.ofNat 64 dd) (dd - (j - 8)) := by
  rw [show dd - (j - 8) = dd - j + 8 by lia, memRegion_split _ (dd - j) 8 (by lia), top_addr hj hd]
  exact Entails.refl _

omit [XHost] in
/-- The re-entry's three words (the pushed prefix, the pushed cell, the pad) on the grant left below them: the grant
up to the return cell. -/
theorem fold_re3 {r a b : BitVec 64} {dd : Nat} (h24 : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ⊢
      memRegion (r - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 24) h24 hd]
  have h3 := room_up_region (r := r) (j := 24) (by lia) h24 hd
  have h2 := room_up (r := r) (v := b) (j := 16) (by lia) (by lia) hd
  have h1 := room_up (r := r) (v := a) (j := 8) (by lia) (by lia) hd
  simp only [show (24 : Nat) - 8 = 16 from rfl, show (16 : Nat) - 8 = 8 from rfl, show (8 : Nat) - 8 = 0 from rfl,
    Nat.sub_zero] at h1 h2 h3
  have e1 : (((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - BitVec.ofNat 64 dd) (dd - 24)) =
      ((memRegion (r - BitVec.ofNat 64 dd) (dd - 24) ∗ memRegion (r - 24#64) 8) ∗ ((r - 16#64) ↦₆₄ b)) ∗
        ((r - 8#64) ↦₆₄ a) := by ac_rfl
  rw [e1]
  exact entails_trans (sepConj_mono_left (sepConj_mono_left h3)) (entails_trans (sepConj_mono_left h2) h1)

/-- **The walk again** (`inst_rev_go_m` at the reservation `dd - 32`) with three words pushed below the return cell
(the room `dd - 24` in one piece): the callee's post opened (six ghosts, the last the value `c'` of the cell 3840 at
the callee's return, which the caller overwrites with the pushed word; the generation is the callee's entry's). -/
theorem re_call {V : Tables2} {dm dd : Nat} {e : Int64}
    (hc : (goMC V dm true (dd - 32)).Meets (dd - 32) e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x' : GoMArgs V} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x'.img ∗ V.cells s.regs.r14.toBitVec x'.vi ∗
        WalkCellsM s.regs.r14.toBitVec x'.toGoArgs x'.gen x'.ws x'.c48) ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 32)).args x' (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 32)).acc x' (callEntry s 0).noMem)
    (hstk : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : List (BitVec 64)) (c' : BitVec 64),
      instRevGoF2 memoNever x'.args x'.vs.length x'.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := x'.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 x'.img img' →
      ws'.length = aWords → (x'.mi = true → MemoInv x'.q x'.args x'.vs.length st' x'.gen ws') → StampsLe x'.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗
          WalkCellsM s.regs.r14.toBitVec x'.toGoArgs x'.gen ws' c') ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := x') (D := dd - 24) (F := F) htgt hc (by lia) (by lia) hmem hal hdf hargs ?_ ?_
    hacc hstk
  · intro s' _
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', -, hg'⟩ := hφ
    obtain rfl : gen' = x'.gen := hg'.1 rfl
    exact hret s' st' img' vi' x'.gen ws' c' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-- The two memo words and the rest of the frame given back: the return cell and the whole grant. -/
theorem frame2_open {r0 ra key sa : BitVec 64} {dd : Nat} {X : SepProp} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    frame2 r0 ra key sa dd ∗ X ⊢ (r0 ↦₆₄ ra) ∗ memRegion (r0 - BitVec.ofNat 64 dd) dd ∗ X := by
  simp only [frame2]
  rw [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_left (fold2 h16 hd))

theorem wpS_restate {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (P : MachineData → Prop) (hP : P s) (h : ∀ s', P s' → wpS p Q E s' M) :
    wpS p Q E s M := h s hP

set_option maxHeartbeats 8000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨hsp0, hsaved0, hdf0, hkept0, hdi0, hbp0, hg, htag⟩ := hpre
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -, hrest⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp
  have hdd16 : 16 ≤ dd := by have := hrsp hg; lia
  refine wpS_conseq (fun m' hm' => Satisfies.mono (frame2_open hdd16 hdd) hm') ?_
  xstep 2
  refine wpS_restate (fun s' => s'.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s' ∧ s'.df = false ∧
      Kept t s' ∧ s'.regs.rdi = t.regs.rdi ∧ s'.regs.rbp = t.regs.rbp) ⟨?_, ?_, ?_, Kept.intro, ?_, ?_⟩ ?_
  · exact UInt64.toBitVec_inj.mp (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec; rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  · exact hsaved0
  · exact hdf0
  · exact hdi0
  · exact hbp0
  intro s hpre
  clear hsp0 hsaved0 hdf0 hkept0 hdi0 hbp0
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hbp⟩ := hpre
  obtain ⟨hbx, -, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  simp only [MachineData.noMem] at hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Walk.GoM.St.init x) :=
    ConLecheX86.F2.Prove.Walk.GoM.StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp']; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp']; exact hstk.1
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hok hdec
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by lia) htg htag)
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hv hcut hsi1
  rw [← hdi] at hdec hv htg hfl hspan hdi32 hcut
  rw [← hbp] at hsi1 hdi' hcut
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by lia
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl.1
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
    WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp']
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; lia
  have hsplit : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd =
      memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [memRegion_split_top (n := 8) (by lia) hdd, sepConj_comm, addr_sub (by lia) hdd]
  have hsplit' : ∀ X : SepProp, memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ X =
      memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ X) := by
    intro X; rw [hsplit, sepConj_assoc]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rn2, an2⟩ := hU.pair s.regs.rdi.toBitVec 8 2 rfl hw3
  xstep 6
  rotate_left
  ·
    rename_i hj
    rw [hfl'] at hj ⊢
    have hj' : i - s.regs.rbp.toBitVec.toNat < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
    have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat =
        (2 ^ 64 - (i - s.regs.rbp.toBitVec.toNat)) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hrc]
    have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
        (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 =
        x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) := by
      have := x.top.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
      lia
    have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by lia
    have hag := args_get' x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, x.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := arg_dec hAD hag
    have hwk := MkApp.kid_facts2 hok (by rw [hEw]; rfl)
    xstep 2
    rotate_left
    · rename_i hne
      rw [hJ]
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < x.img.us.length := by lia
      have hK : BitVec.ofNat 64 i - s.regs.rbp.toBitVec = BitVec.ofNat 64 (i - s.regs.rbp.toBitVec.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [hrc, BitVec.toNat_ofNat]; lia)
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := by
        intro h; rw [hK, h] at hne; simp at hne
      have hbpN : BitVec.ofNat 64 s.regs.rbp.toBitVec.toNat = s.regs.rbp.toBitVec := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [region_top_split (n := 24) (by lia) hdd]
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU1 => ?_)
      obtain ⟨rvh, avh⟩ := hU1.high (BitVec.setWidth 64 vw) hvwL
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = true := by assumption
        rw [hsw] at hjbe
        have hcut' : lbrCut x.st vw.toNat s.regs.rbp.toBitVec.toNat = false := nocut_of_jbe hok hEw hsi1 rfl hjbe
        rw [hK]
        simp only [BitVec.neg_neg]
        refine re_call (ih (dd - 32) (by lia))
          (x' := reArgs x (i - s.regs.rbp.toBitVec.toNat) s.regs.rbp.toBitVec.toNat Ew)
          (F := memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (s.regs.rsp.toBitVec - 16#64) ↦₆₄ x.c48 ∗
            (s.regs.rsp.toBitVec - 8#64) ↦₆₄ BitVec.ofNat 64 x.k ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
          (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ (re_acc hacc h14 h15) ?_ ?_ ?_
        · have hj16 : i - s.regs.rbp.toBitVec.toNat < 2 ^ 16 := by lia
          simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, reArgs, kd48, k48, hbpN,
            kF_of_lt hj16]
          xent
        · (try rw [hsp']); ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · refine re_args hargs (RestOK.arg hrest hag hcut' hEw) (by lia) (by lia) (by lia) ?_ ?_ ?_ ?_ ?_ rfl
          · show (BitVec.setWidth 64 vw).toNat < 2 ^ 32
            rw [hsw]; exact hwk.2.2
          · show x.st.decodeE (BitVec.setWidth 64 vw).toNat = some Ew
            rw [hsw]; exact hEw
          · exact hsi1
          · show lbrCut x.st (BitVec.setWidth 64 vw).toNat s.regs.rbp.toBitVec.toNat = false
            rw [hsw]; exact hcut'
          · intro hl
            simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hl ⊢
            have := hrsp hg
            rw [hsp'] at hl ⊢
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact stack_kid hstk (j := 32) (by lia) hdd (by (try rw [hsp']); ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4
            (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        · intro s2 st' img' vi' gen' ws' c' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          have hr : instRevGoF2 memoNever x.args x.vs.length (i - s.regs.rbp.toBitVec.toNat) vw.toNat
              s.regs.rbp.toBitVec.toNat { st := x.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
            rw [← hsw]; exact hrun
          have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ :=
            StOK.re hok hAD (by lia) hsi1 hcut' hEw hr hok' hvok' (by rw [← h14]; exact hva') hgr hwl' (hm' rfl)
              hsl'
          simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, reArgs]
          xrun hk
          xend
          refine go_ret (v := ra.toBitVec) hdd ⟨st', img', vi', gen', ws'⟩ ?_ rfl hsaved hkept ?_ hc1 ?_
          · show s.regs.rsp.toBitVec + 8#64 = _
            rw [hsp']
          · exact go_bvar_reent (by rw [← hdi]; exact hv) (by rw [← hbp]; exact hj') hkn
              (args_size x ▸ Nat.le_refl _) (by rw [← hbp]; exact hag) (by rw [← hbp]; exact h0)
              (by rw [← hbp]; exact hcut') (by rw [← hbp]; exact hr) (by rw [← hbp]; exact hdi')
          · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
              (fold_re3 (r := t.regs.rsp.toBitVec) (a := BitVec.ofNat 64 x.k) (b := x.c48) (by lia) hdd))) ?_
            rw [← hsp', ← h14, ← h15]
            simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            xsep hm
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut x.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hok hEw hsi1 rfl hjbe
        xend
        refine go_ret (v := ra.toBitVec) hdd (ConLecheX86.F2.Prove.Walk.GoM.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
        · show s.regs.rsp.toBitVec + 8#64 = _
          rw [hsp']
        · show Run x t (BitVec.setWidth 64 vw).toNat x.st
          rw [hsw]
          exact go_bvar_arg (by rw [← hdi]; exact hv) (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
            (by rw [← hbp]; exact hag) (Or.inr (by rw [← hbp]; exact hcut1)) (by rw [← hbp]; exact hdi')
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
            (X86WP.Heap.Entails.of_eq (region_top_split (r := t.regs.rsp.toBitVec) (n := 24) (by lia) hdd).symm))) ?_
          rw [hsp', h14, h15] at hm
          simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
            WalkCells, StateCells]
          xsep hm
    ·
      xrun hk
      rename_i h0
      rw [hJ]
      xend
      refine go_ret (v := ra.toBitVec) hdd (ConLecheX86.F2.Prove.Walk.GoM.St.init x) ?_ hdf hsaved hkept ?_ hc0 ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp']
      · show Run x t (BitVec.setWidth 64 (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32)).toNat
          x.st
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
        have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := by
          have h0x : BitVec.ofNat 64 i - s.regs.rbp.toBitVec = 0 := by
            have := congrArg (fun v => -v) h0; simpa using this
          have := congrArg BitVec.toNat h0x; rw [hrc] at this; simpa using this
        exact go_bvar_arg (by rw [← hdi]; exact hv) (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
          (by rw [← hbp]; exact hag) (Or.inl (by rw [← hbp]; exact h0')) (by rw [← hbp]; exact hdi')
      · rw [hsp', h14, h15] at hm
        simp only [cellsAt, ConLecheX86.F2.Prove.Walk.GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
          WalkCells, StateCells]
        xsep hm
  ·
    xrun hk
    rename_i hj
    rw [hfl'] at hj ⊢
    have hj' : ¬ i - s.regs.rbp.toBitVec.toNat < x.k := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hrc, hkN] at hj; exact hj
    rw [hsplit']
    refine vc_call_room (st := x.st) (img := x.img) (vi := x.vi) (D := dd - 8)
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 ∗ R)
      cal.bvar (by xtgt) (by lia) (by lia) ?_ ?_ hdf ⟨hok, hvok, trivial⟩ ?_ ?_ ?_ ?_
    · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ _)
      simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [h14, h15]; exact ⟨hsa, hva⟩
    · exact (stack_kid hstk (j := 16) (by lia) hdd (by rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4
        (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5) (any_absorb (any_absorb (any_absorb hm')))))
    · intro s2 st' img' vi' hrun hok' hvok' hva' hgr
      have hrun' : x.st.mkBVar2 (i - x.k) = some (s2.regs.rax.toBitVec.toNat, st') := by
        have e : (BitVec.ofNat 64 i - BitVec.ofNat 64 x.k).toNat = i - x.k := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
        rw [← e]; exact hrun
      have hspec := mkBVar2_spec hok.wf hrun'
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', vi', x.gen, x.ws⟩ :=
        hc0.maker hok' hvok' (by rw [← h14]; exact hva') hgr hspec.2.1
      xrun hk
      xend
      refine go_ret (v := ra.toBitVec) hdd ⟨st', img', vi', x.gen, x.ws⟩ ?_ rfl hsaved hkept ?_ hc1 ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp']
      · exact go_bvar_lower (by rw [← hdi]; exact hv) (by rw [← hbp]; exact hj') hrun' (by rw [← hbp]; exact hdi')
      · rw [← hsp', hsplit', h14, h15]
        simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [h14, h15] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
