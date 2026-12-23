import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86Text.F2
import ConLecheX86.M1.LinkIntern
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.F5.MkAppNTables2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)

namespace ConLecheX86.F2.Prove.F5.MkAppN

def b0 : Program := ⸨prog|
mk_app_n:
  subq %rcx, %rdx
  jae mk_app_n__none
  cmpq $-1, %rdx
  je mk_app_n__one
  cmpq $-2, %rdx
  je mk_app_n__two
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %eax
  leaq (%rsi,%rcx,4), %rbx
  movq %rdx, %rbp⸩

def b1 : Program := ⸨prog|
mk_app_n__loop:
  movl %eax, %edi
  movl (%rbx,%rbp,4), %esi
  callq st_mk_app
  addq $1, %rbp
  jne mk_app_n__loop
  popq %r12
  popq %rbp
  popq %rbx⸩

def b2 : Program := ⸨prog|
mk_app_n__ret:
  retq⸩

def b3 : Program := ⸨prog|
mk_app_n__none:
  movl %edi, %eax
  retq⸩

def b4 : Program := ⸨prog|
mk_app_n__one:
  movl -4(%rsi,%rcx,4), %esi
  jmp st_mk_app⸩

def b5 : Program := ⸨prog|
mk_app_n__two:
  pushq %rbx
  leaq (%rsi,%rcx,4), %rbx
  movl -8(%rbx), %esi
  callq st_mk_app
  movl %eax, %edi
  movl -4(%rbx), %esi
  popq %rbx
  jmp st_mk_app⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.mk_app_n := by rfl

/-- The cell address at the loop head: with `rbx = b + 4 j` and `rbp = i - j + n` (mod `2^64`),
`rbx + rbp * 4 = b + 4 i + 4 n`. -/
theorem addr_rot (b i j : BitVec 64) (n : Nat) :
    b + i * 4#64 + BitVec.ofNat 64 (4 * n) = (b + j * 4#64) + (i - j + BitVec.ofNat 64 n) * 4#64 := by
  have h4 : BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 n * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  rw [h4]
  grind

inductive Cut | entry | one | two | loop (st : Store) (img : StoreImg2) (n : Nat)

variable [XHost]

def cuts (V : Tables2) (dg : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "mk_app_n"
    | .one => "mk_app_n__one"
    | .two => "mk_app_n__two"
    | .loop _ _ _ => "mk_app_n__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mkAppNC V).args x t ∧ (mkAppNC V).acc x t ∧
        StackAt (dg + 32) s.regs.rsp.toBitVec
    | .one => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rcx = t.regs.rcx ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mkAppNC V).args x t ∧ (mkAppNC V).acc x t ∧
        StackAt (dg + 32) s.regs.rsp.toBitVec ∧ x.cs.length = 1
    | .two => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rcx = t.regs.rcx ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mkAppNC V).args x t ∧ (mkAppNC V).acc x t ∧
        StackAt (dg + 32) s.regs.rsp.toBitVec ∧ x.cs.length = 2
    | .loop st img n => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = t.regs.rsi.toBitVec + t.regs.rcx.toBitVec * 4#64 ∧
        s.regs.rbp.toBitVec = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec + BitVec.ofNat 64 n ∧
        s.regs.r12 = t.regs.r12 ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ n < x.cs.length ∧ x.cs.length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat ∧
        (st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ (∀ c ∈ x.cs, (st.decodeE c.toNat).isSome) ∧
        mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) =
          mkAppNWF2 st s.regs.rax.toBitVec.toNat ((x.cs.drop n).map (·.toNat)) ∧
        StoreImgOK2 st img ∧ V.ok st img x.vi ∧ StoreStep2 x.st st x.img img ∧ x.st.Ext st ∧
        StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
        RdOK (cellAt t) (4 * x.cs.length) ∧
        X86WP.RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 40) ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) (dg + 40)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗ ((mkAppNC V).pre x t.noMem ∗ R))
    | .one => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
          (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))
    | .two => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
          (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))
    | .loop _ img _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
          (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .one => fun _ => 0
    | .two => fun _ => 0
    | .loop _ _ n => fun _ => x.cs.length - n

/-! ## Stack grant and return -/

omit [XHost] in
/-- The grant of `dg + 8` bytes below `r`, as the call consumes it: its return slot, then the callee's. -/
theorem grant_call (r : BitVec 64) (dg : Nat) (hd : dg + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 8)) (dg + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg := by
  have ha : r - BitVec.ofNat 64 (dg + 8) = r - 8#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 8 - 8 = dg by omega, ha]

omit [XHost] in
/-- The grant of `dg + 32` bytes below the entry `rsp` `r`, as the frame holds it at a return: the three pushed
words, the return slot, the callee's grant. -/
theorem grant_frame (r : BitVec 64) (dg : Nat) (hd : dg + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 32)) (dg + 32) =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
         memRegion (r - 32#64 - BitVec.ofNat 64 dg) dg))) := by
  have ha : r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 -
      BitVec.ofNat 64 dg = r - 32#64 - BitVec.ofNat 64 dg := by
    generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [region_top_split (n := 8) (by omega) (by omega), show dg + 32 - 8 = dg + 24 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dg + 24 - 8 = dg + 16 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dg + 16 - 8 = dg + 8 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8)
      (by omega) (by omega),
    show dg + 8 - 8 = dg by omega, ha]

omit [XHost] in
/-- The grant of `dg + 32` bytes below the entry `rsp` `r`, as the two-argument exit uses it: the pushed word,
the call's return slot, the callee's grant, and 16 bytes left below. -/
theorem grant_two (r : BitVec 64) (dg : Nat) (hd : dg + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 32)) (dg + 32) =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 dg) dg ∗
         memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 dg - BitVec.ofNat 64 16) 16)) := by
  rw [region_top_split (n := 8) (by omega) (by omega), show dg + 32 - 8 = dg + 24 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dg + 24 - 8 = dg + 16 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := dg) (by omega) (by omega),
    show dg + 16 - dg = 16 by omega]

/-- A return of `mk_app_n`: what the contract's outcome asks, from the result and the memory. -/
theorem out_ret {V : Tables2} {d : Nat} (hd : d ≤ 2 ^ 64) {x : Args V} {R : SepProp} {ra : Int64}
    {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' x.vi ∧ V.acc t.regs.r14.toBitVec x.vi ∧
      StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧ LiveE st' st.regs.rax.toBitVec.toNat)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R)) :
    (mkAppNC V).Outcome d x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right x.vi
    (SepProp.pure_intro ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
      hres.2.2.2.2.2.2, rfl⟩)))

/-! ## The store step -/

omit [XHost] in
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top,
    ⟨h2.tabs.1.trans h1.tabs.1, h2.tabs.2.1.trans h1.tabs.2.1, h2.tabs.2.2.1.trans h1.tabs.2.2.1,
      h2.tabs.2.2.2.1.trans h1.tabs.2.2.2.1, h2.tabs.2.2.2.2.1.trans h1.tabs.2.2.2.2.1,
      h2.tabs.2.2.2.2.2.trans h1.tabs.2.2.2.2.2⟩⟩

omit [XHost] in
/-- A node's cache words lie inside its footprint. -/
theorem cacheWords_lt (v : Node) (w : Nat) (hw : w ∈ cacheWords2 v) : 2 * w + 1 < v.units := by
  unfold cacheWords2 at hw
  unfold Node.units
  by_cases hs : v.small = true
  · simp [hs] at hw
  · simp only [hs, Bool.false_eq_true, if_false] at hw ⊢
    have : w < v.words := by
      rcases v with (e | l | us | nn | str | b)
      · cases e <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> (try split) <;> omega
      · simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢; omega
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · cases nn <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> omega
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
    omega

omit [XHost] in
/-- No step: the store and its image as they are. -/
theorem step_refl (st : Store) (img : StoreImg2) : StoreStep2 st st img img := by
  unfold StoreStep2
  refine ⟨Grow2.refl _, ?_, rfl, rfl, rfl, ConLecheX86.Prove.View.StoreStepR.refl st⟩
  intro k ent hk h0
  rw [h0] at hk
  cases hk

omit [XHost] in
/-- One `st_mk_app` after a store step is a store step: an old node keeps its cache words (`Grow` keeps the words
below the old top, and a node's cache words lie inside it), a new node is the `app` node at the old top, whose
cache word 2 is 0 (`Fresh0`); `intern` keeps `decl`. -/
theorem step_mkApp {st0 st st' : Store} {img0 img img' : StoreImg2} {f a h : Handle}
    (hs : StoreStep2 st0 st img0 img) (hok : StoreImgOK2 st img) (hmk : st.mkApp2 f a = some (h, st'))
    (hgr : Grow2 img img') (hx0 : st0.Ext st) (hk : st.KidsOK (.e (.app f a))) :
    StoreStep2 st0 st' img0 img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 (v := .e (.app f a))
    hmk
  have hR : ConLecheX86.Prove.View.StoreStepR st0 st' :=
    ConLecheX86.Prove.View.StoreStepR.trans hx0 hs.decl' hs.natRes hs.strRes hs.rbits
      (ConLecheX86.Prove.View.storeStepR_intern2 (v := .e (.app f a)) hok.wf hk rfl hmk)
  unfold StoreStep2 at hs ⊢
  obtain ⟨hg, hc, hd⟩ := hs
  have hd' : st'.decl = st0.decl ∧ st'.natRes = st0.natRes ∧ st'.strRes = st0.strRes ∧
      ConLecheX86.Prove.View.StoreStepR st0 st' :=
    ⟨hfl.1.trans hd.1, hfl.2.1.trans hd.2.1, hfl.2.2.trans hd.2.2.1, hR⟩
  have hold : ∀ (k : Handle) (ent : Entry), st.nodes[k]? = some ent → st0.nodes[k]? = none →
      ∀ w ∈ cacheWords2 ent.node, u64At img'.us (k + 2 * w) = 0#64 := by
    intro k ent hk h0 w hw
    have h1 := (hok.wf2.span k ent hk).2
    have h2 := cacheWords_lt ent.node w hw
    rw [u64At_congr (fun m hm => hgr.old m (by rw [hok.top]; simp only [Handle] at h1 ⊢; omega))]
    exact hc k ent hk h0 w hw
  rcases ConLecheX86.Link.intern2_cases (v := .e (.app f a)) hmk with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact ⟨grow_trans hg hgr, hold, hd'⟩
  · refine ⟨grow_trans hg hgr, fun k ent hk h0 w hw => ?_, hd'⟩
    rw [ConLecheX86.Link.addNode2_nodes] at hk
    split at hk
    · rename_i htk
      subst htk
      cases hk
      simp [cacheWords2, Node.small] at hw
    · exact hold k ent hk h0 w hw

omit [XHost] in
/-- A handle that decodes as an expression is live. -/
theorem liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  simp only [LiveE, Store.viewE?, hv, Option.isSome_some]

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 32 < 2 ^ 64)
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((mkAppNC V).Outcome (dg + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdi, hsi, hdx, hcx, hdf, hkept, hal, ⟨hok, hvok, hfd, hcd, hlen⟩, ⟨hsa, hva, hra⟩,
    ⟨hsr, hsw⟩⟩ := hpre
  have hf32 := (MkApp.kid_facts2 hok hfd).2
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  have hcxl := t.regs.rcx.toBitVec.isLt
  xrun hk
  ·
    have hc : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hlt : t.regs.rdx.toBitVec.toNat < t.regs.rcx.toBitVec.toNat := by
      rw [← hdx, ← hcx]; simpa [BitVec.ult] using hc
    have hz' : s.regs.rdx.toBitVec - s.regs.rcx.toBitVec = 18446744073709551615#64 := by assumption
    have h1 : x.cs.length = 1 := by
      rw [hlen, ← hdx, ← hcx]
      rw [← hdx, ← hcx] at hlt
      have h2 := congrArg BitVec.toNat hz'
      rw [BitVec.toNat_sub] at h2
      have h3 := s.regs.rcx.toBitVec.isLt
      simp only [BitVec.toNat_ofNat] at h2
      omega
    xcut .one
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | assumption
        | exact hsaved
        | exact ⟨hok, hvok, hfd, hcd, hlen⟩
        | exact ⟨hsa, hva, hra⟩
        | exact ⟨hsr, hsw⟩
    · simp only [mkAppNC, MachineData.noMem] at hm
      xsep hm
  ·
    have hc : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hlt : t.regs.rdx.toBitVec.toNat < t.regs.rcx.toBitVec.toNat := by
      rw [← hdx, ← hcx]; simpa [BitVec.ult] using hc
    have hz' : s.regs.rdx.toBitVec - s.regs.rcx.toBitVec = 18446744073709551614#64 := by assumption
    have h2 : x.cs.length = 2 := by
      rw [hlen, ← hdx, ← hcx]
      rw [← hdx, ← hcx] at hlt
      have h2 := congrArg BitVec.toNat hz'
      rw [BitVec.toNat_sub] at h2
      have h3 := s.regs.rcx.toBitVec.isLt
      simp only [BitVec.toNat_ofNat] at h2
      omega
    xcut .two
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | assumption
        | exact hsaved
        | exact ⟨hok, hvok, hfd, hcd, hlen⟩
        | exact ⟨hsa, hva, hra⟩
        | exact ⟨hsr, hsw⟩
    · simp only [mkAppNC, MachineData.noMem] at hm
      xsep hm
  ·
    have hc : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hlt : t.regs.rdx.toBitVec.toNat < t.regs.rcx.toBitVec.toNat := by
      rw [← hdx, ← hcx]; simpa [BitVec.ult] using hc
    xcut (.loop x.st x.img 0)
    · refine ⟨?_, ?_, ?_, ?_, ?_, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, by omega, hlen,
        ?_, hcd, ?_, hok, hvok, step_refl _ _, Store.Ext.refl _, hsa, hva, hra, ?_, ?_⟩
      · rw [hsp]
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        bv_omega
      · show _ = t.regs.rsi.toBitVec + t.regs.rcx.toBitVec * 4#64
        rw [← hsi, ← hcx]
      · first
        | (rw [hdx, hcx]; done)
        | (rw [hdx, hcx]; simp)
      · exact hsaved.2.2.1
      · show (x.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat).isSome
        rw [hrax]; exact hfd
      · show _ = mkAppNWF2 x.st (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat _
        rw [hrax]
      · exact hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      · exact hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    · rw [grant_call _ _ (by omega), hsaved.1, hsaved.2.1, hsaved.2.2.1] at hm
      simp only [mkAppNC, MachineData.noMem] at hm
      xnorm_at hm
      xsep hm
    · show x.cs.length - 0 < 2 ^ 64
      omega
  ·
    have hc : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hge : t.regs.rcx.toBitVec.toNat ≤ t.regs.rdx.toBitVec.toNat := by
      rw [← hdx, ← hcx]; simpa [BitVec.ult] using hc
    have hcs : x.cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    xend
    refine out_ret (by omega) x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, hvok, hva, step_refl _ _, Store.Ext.refl _, ?_⟩ ?_
    · show mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) =
        some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, x.st)
      rw [hrax, hcs]; rfl
    · show LiveE x.st (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat
      rw [hrax]; exact liveE_of_decodeE hfd
    · show m ⊨ _
      rw [hsp] at hm
      simp only [mkAppNC, MachineData.noMem] at hm
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

/-! ## Opening a callee's post, ending at a give-up -/

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

omit [XHost] in
/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- One step of the model: the head applied to the next cell. -/
theorem mkAppNW_cons {st st' : Store} {f a h : Handle} (as : List Handle) (hmk : st.mkApp2 f a = some (h, st')) :
    mkAppNWF2 st f (a :: as) = mkAppNWF2 st' h as := by
  simp only [mkAppNWF2, hmk]

omit [XHost] in
theorem drop_getD {α : Type} {l : List α} {n : Nat} (hn : n < l.length) (d : α) :
    l.drop n = l.getD n d :: l.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

/-! ## The loop -/

omit [XHost] in
/-- The cell `n` of the read-only argument list, at the address the loop's load
names. -/
theorem cells_at (a : BitVec 64) (cs : List (BitVec 32)) (n : Nat) (hn : n < cs.length) {e : BitVec 64}
    (he : a + BitVec.ofNat 64 (4 * n) = e) :
    (a ↦₃₂ᵣ* cs) = ((a ↦₃₂ᵣ* cs.take n) ∗ (e ↦₃₂ᵣ cs.getD n 0#32) ∗ ((e + 4#64) ↦₃₂ᵣ* cs.drop (n + 1))) := by
  rw [ConLecheX86.Prove.F9.words32RO_split a cs n hn, ConLecheX86.Prove.F9.ofNat_mul4, he]

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (st : Store) (img : StoreImg2) (n : Nat) :
    (cuts V dg x R ra t).Region ((mkAppNC V).Outcome (dg + 32) x R ra t) (.loop st img n) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hn, hlen, hacc, hcd, hinv, hok, hvok, hss, hx0,
    hsa, hva, hra, hsr, hsw⟩ := hpre
  have he : cellAt t + BitVec.ofNat 64 (4 * n) = s.regs.rbx.toBitVec + s.regs.rbp.toBitVec * 4#64 := by
    rw [hbx, hbp, cellAt]
    exact addr_rot _ _ _ n
  rw [cells_at (cellAt t) x.cs n hn he]
  have hrd : RdOK (s.regs.rbx.toBitVec + s.regs.rbp.toBitVec * 4#64) 4 := he ▸ hra.sub (4 * n) 4 (by omega)
  have ha32 := (MkApp.kid_facts2 hok hacc).2
  have hcn : x.cs.getD n 0#32 ∈ x.cs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  xrun hk
  xcallHe hmk with (⟨st, img, s.regs.rax.toBitVec.toNat, (x.cs.getD n 0#32).toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    · show (BitVec.setWidth 64 (x.cs.getD n 0#32)).toNat = (x.cs.getD n 0#32).toNat
      rw [BitVec.toNat_setWidth]; have := (x.cs.getD n 0#32).isLt; omega
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
      hends.2.2.2.1.trans h15, hends.2.2.2.2.1, kept_trans hkept hends.2.2.2.2.2⟩,
      any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))⟩))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [afterCall, MachineData.noMem] at hmk' hgr'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hacc
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hcd _ hcn)
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hstep : mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) =
        mkAppNWF2 st' s'.regs.rax.toBitVec.toNat ((x.cs.drop (n + 1)).map (·.toNat)) := by
      rw [hinv, drop_getD hn 0#32, List.map_cons, mkAppNW_cons _ hmk']
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp hss hok hmk' hgr' hx0 ⟨hacc, hcd _ hcn⟩
    have hcxl := t.regs.rcx.toBitVec.isLt
    xrun hk
    ·
      have hc : (s.regs.rbp.toBitVec + 1#64 == 0#64) = false := by assumption
      have hne : s.regs.rbp.toBitVec + 1#64 ≠ 0#64 := by simpa using hc
      have hlt1 : n + 1 < x.cs.length := by
        rcases Nat.lt_or_ge (n + 1) x.cs.length with h | h
        · exact h
        · exfalso
          apply hne
          have hj : t.regs.rcx.toBitVec = t.regs.rdx.toBitVec + BitVec.ofNat 64 (n + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have := t.regs.rcx.toBitVec.isLt
            omega
          rw [hbp, hj]
          grind
      xcut (.loop st' img' (n + 1))
      · refine ⟨hsp, hal, hbx, ?_, h12, h13, h14, h15, rfl, hkept, hlt1, hlen, ?_, ?_, hstep, hok', hvok',
          hss', hx0.trans hX, StoreAcc2.of_grow hsa hgr', hva, hra, hsr, hsw⟩
        · show s.regs.rbp.toBitVec + 1#64 = _
          rw [hbp, BitVec.add_assoc, BitVec.ofNat_add]
        · show (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome
          rw [hdec]; rfl
        · intro c hc'
          obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 (hcd c hc')
          rw [ConLecheX86.Link.decodeE_ext hX he']; rfl
      · rw [cells_at (cellAt t) x.cs n hn he]
        rw [h14, h15] at hm
        xsep hm
      · show x.cs.length - (n + 1) < x.cs.length - n
        omega
    ·
      have hc : s.regs.rbp.toBitVec + 1#64 = 0#64 := by assumption
      have hlast : n + 1 = x.cs.length := by
        rw [hbp] at hc
        have hj : t.regs.rcx.toBitVec = t.regs.rdx.toBitVec + BitVec.ofNat 64 (n + 1) := by grind
        have h1 := congrArg BitVec.toNat hj
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        have := t.regs.rcx.toBitVec.isLt
        omega
      xend
      refine out_ret (by omega) st' img' ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨?_, hok', hvok', hva, hss', hx0.trans hX, ?_⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; bv_omega
      · show mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = some (s'.regs.rax.toBitVec.toNat, st')
        rw [hstep, List.drop_eq_nil_of_le (by omega), List.map_nil]
        rfl
      · exact liveE_of_decodeE (by rw [hdec]; rfl)
      · show m ⊨ _
        rw [grant_frame _ _ hdg, hsp, cells_at (cellAt t) x.cs n hn he]
        rw [h14, h15] at hm
        xnormt
        xsep hm

/-! ## One argument: the tail jump -/

/-- **The tail jump to `st_mk_app` with one argument cell `c`**, at the entry `rsp` of `mk_app_n`: `st_mk_app`'s
contract with reservation `dg`, the lower 32 bytes of `mk_app_n`'s reservation, the other tables and the cells in its
frame; its answer is `mkAppNW st f [c]`, its give-up `mk_app_n`'s. -/
theorem one_jmp {V : Tables2} (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData} {c : BitVec 32} {T : MachineState → Prop}
    (sj : MachineData)
    (hrsp : sj.regs.rsp = t.regs.rsp) (hdf : sj.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t sj)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdi : sj.regs.rdi = t.regs.rdi) (hsi : sj.regs.rsi.toBitVec = BitVec.setWidth 64 c)
    (hcs : x.cs = [c]) (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi)
    (hfd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome) (hcd : ∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hva : V.acc t.regs.r14.toBitVec x.vi)
    (hstk : StackAt (dg + 32) t.regs.rsp.toBitVec)
    (hm : sj.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))
    (hT : ∀ st, (mkAppNC V).Outcome (dg + 32) x R ra t st → T st) :
    X86WP.Runs (Kraken.Labels.label! "st_mk_app") sj T := by
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hcm : c ∈ x.cs := by rw [hcs]; exact List.mem_singleton_self c
  have ha := hcd c hcm
  have hsi' : sj.regs.rsi.toBitVec.toNat = c.toNat := by
    rw [hsi, BitVec.toNat_setWidth]; have := c.isLt; omega
  have h1 : sj.dmem ⊨ (sj.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (sj.regs.rsp.toBitVec - BitVec.ofNat 64 dg) dg ∗
      (StoreCells2 sj.regs.r15.toBitVec sj.regs.r14.toBitVec x.img ∗
        (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) 32 ∗
          ((V.cells t.regs.r14.toBitVec x.vi ∗ (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))) := by
    rw [hrsp, h14, h15]
    rw [memRegion_split_top (n := dg) (by omega) hdg, show dg + 32 - dg = 32 by omega] at hm
    xsep hm
  refine hmk.use (x := (⟨x.st, x.img, t.regs.rdi.toBitVec.toNat, c.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
    (R := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) 32 ∗
      ((V.cells t.regs.r14.toBitVec x.vi ∗ (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R)) (ra := ra)
    ⟨by show sj.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; exact hal, hdf,
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by omega) h) (sat_split_retCell h1)⟩
    ⟨hok, hfd, ha, by show sj.regs.rdi.toBitVec.toNat = _; rw [hdi], hsi'⟩
    (by show StoreAcc2 sj.regs.r15.toBitVec sj.regs.r14.toBitVec x.img; rw [h14, h15]; exact hsa)
    (by
      show StackAt dg sj.regs.rsp.toBitVec
      rw [hrsp]
      exact ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩) ?_
  intro st ho
  apply Eventually.done
  apply hT
  rcases ho with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, -, -⟩ | ⟨he, hm1⟩
  · obtain ⟨sd, spc⟩ := st
    dsimp only at hpc hrsp1 hdf1 hsv1 hm1
    subst hpc
    have hh := X86WP.Heap.sat_join_owned (by decide)
      (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_join_owned (by omega) h) hm1)
    obtain ⟨st', img', hφ, hh'⟩ := sat_open2 hh
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [MachineData.noMem] at hmk' hh'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp (step_refl _ _) hok hmk' hgr' (Store.Ext.refl _) ⟨hfd, ha⟩
    refine out_ret (by omega) st' img' (by rw [hrsp1, hrsp]; rfl) hdf1
      ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩ Kept.intro
      ⟨?_, hok', hvok', hva, hss', hX, liveE_of_decodeE (by rw [hdec]; rfl)⟩ ?_
    · rw [hcs, List.map_cons, List.map_nil, mkAppNW_cons _ hmk']
      rfl
    · rw [hrsp, h14, h15] at hh'
      rw [memRegion_split_top (n := dg) (by omega) hdg, show dg + 32 - dg = 32 by omega]
      xsep hh'
  · right
    obtain ⟨hex, -, he14, he15, hedf, -⟩ := he
    refine ⟨⟨?_, by exact he14.trans h14, by exact he15.trans h15, hedf, Kept.intro⟩, any_absorb (any_absorb hm1)⟩
    rw [hex]
    exact GiveUp.exhausted

set_option maxHeartbeats 4000000 in
theorem r_one {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((mkAppNC V).Outcome (dg + 32) x R ra t) .one := by
  xenter hk
  obtain ⟨hsp, hsaved, hdi, hsi, hcx, hdf, hkept, hal, ⟨hok, hvok, hfd, hcd, hlen⟩, ⟨hsa, hva, hra⟩, hstk,
    h1⟩ := hpre
  have hn : 0 < x.cs.length := by omega
  have hj : t.regs.rcx.toBitVec = t.regs.rdx.toBitVec + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have := t.regs.rcx.toBitVec.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  have he : cellAt t + BitVec.ofNat 64 (4 * 0) =
      s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64 := by
    rw [cellAt, hsi, hcx, hj]
    bv_omega
  rw [cells_at (cellAt t) x.cs 0 hn he]
  have hrd : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64) 4 :=
    he ▸ hra.sub (4 * 0) 4 (by omega)
  xrun hk
  refine exit_runs fun m hm => ?_
  obtain ⟨c, hcs⟩ : ∃ c, x.cs = [c] := by
    match hq : x.cs with
    | [c] => exact ⟨c, rfl⟩
    | [] => simp [hq] at h1
    | _ :: _ :: _ => simp [hq] at h1
  have hc0 : x.cs.getD 0 0#32 = c := by rw [hcs]; rfl
  have hback := cells_at (cellAt t) x.cs 0 hn he
  rw [show s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64 + 4#64 =
    s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 by bv_omega, show (0 : Nat) + 1 = 1 from rfl] at hback
  rw [← hback] at hm
  refine one_jmp hV hdg hmk _ (by exact hsp) (by exact hdf) (by exact hsaved) (by rw [← hsp]; exact hal)
    (by exact hdi) (by rw [← hc0]) hcs hok hvok hfd hcd hsa hva (by rw [← hsp]; exact hstk)
    (by rw [← hsp]; exact hm) (fun st h => Or.inl h)

/-! ## Two arguments: one call, then the tail jump -/

/-- **The tail jump to `st_mk_app` with the last cell**, at the entry `rsp` of `mk_app_n`, from a store `st` with
image `img` reached from the entry's by a store step, the head `f` in `rdi` and the cell `a` in `rsi`, where the
model's answer is `mkAppNW st f [a]`: `st_mk_app`'s contract with reservation `dg`, the lower 32 bytes of
`mk_app_n`'s reservation, the other tables and the cells in its frame; its answer is `mk_app_n`'s, its give-up
`mk_app_n`'s. -/
theorem last_jmp {V : Tables2} (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData} {T : MachineState → Prop}
    (st : Store) (img : StoreImg2) (f a : Nat) (sj : MachineData)
    (hrsp : sj.regs.rsp = t.regs.rsp) (hdf : sj.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t sj)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdi : sj.regs.rdi.toBitVec.toNat = f) (hsi : sj.regs.rsi.toBitVec.toNat = a)
    (hinv : mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = mkAppNWF2 st f [a])
    (hok : StoreImgOK2 st img) (hvok : V.ok st img x.vi) (hss : StoreStep2 x.st st x.img img)
    (hx0 : x.st.Ext st) (hfd : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img) (hva : V.acc t.regs.r14.toBitVec x.vi)
    (hstk : StackAt (dg + 32) t.regs.rsp.toBitVec)
    (hm : sj.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))
    (hT : ∀ st, (mkAppNC V).Outcome (dg + 32) x R ra t st → T st) :
    X86WP.Runs (Kraken.Labels.label! "st_mk_app") sj T := by
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have h1 : sj.dmem ⊨ (sj.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (sj.regs.rsp.toBitVec - BitVec.ofNat 64 dg) dg ∗
      (StoreCells2 sj.regs.r15.toBitVec sj.regs.r14.toBitVec img ∗
        (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) 32 ∗
          ((V.cells t.regs.r14.toBitVec x.vi ∗ (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R))) := by
    rw [hrsp, h14, h15]
    rw [memRegion_split_top (n := dg) (by omega) hdg, show dg + 32 - dg = 32 by omega] at hm
    xsep hm
  refine hmk.use (x := (⟨st, img, f, a⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
    (R := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) 32 ∗
      ((V.cells t.regs.r14.toBitVec x.vi ∗ (cellAt t ↦₃₂ᵣ* x.cs)) ∗ R)) (ra := ra)
    ⟨by show sj.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; exact hal, hdf,
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by omega) h) (sat_split_retCell h1)⟩
    ⟨hok, hfd, ha, hdi, hsi⟩
    (by show StoreAcc2 sj.regs.r15.toBitVec sj.regs.r14.toBitVec img; rw [h14, h15]; exact hsa)
    (by
      show StackAt dg sj.regs.rsp.toBitVec
      rw [hrsp]
      exact ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩) ?_
  intro st2 ho
  apply Eventually.done
  apply hT
  rcases ho with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, -, -⟩ | ⟨he, hm1⟩
  · obtain ⟨sd, spc⟩ := st2
    dsimp only at hpc hrsp1 hdf1 hsv1 hm1
    subst hpc
    have hh := X86WP.Heap.sat_join_owned (by decide)
      (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_join_owned (by omega) h) hm1)
    obtain ⟨st', img', hφ, hh'⟩ := sat_open2 hh
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [MachineData.noMem] at hmk' hh'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp hss hok hmk' hgr' hx0 ⟨hfd, ha⟩
    refine out_ret (by omega) st' img' (by rw [hrsp1, hrsp]; rfl) hdf1
      ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩ Kept.intro
      ⟨?_, hok', hvok', hva, hss', hx0.trans hX, liveE_of_decodeE (by rw [hdec]; rfl)⟩ ?_
    · rw [hinv, mkAppNW_cons _ hmk']
      rfl
    · rw [hrsp, h14, h15] at hh'
      rw [memRegion_split_top (n := dg) (by omega) hdg, show dg + 32 - dg = 32 by omega]
      xsep hh'
  · right
    obtain ⟨hex, -, he14, he15, hedf, -⟩ := he
    refine ⟨⟨?_, by exact he14.trans h14, by exact he15.trans h15, hedf, Kept.intro⟩, any_absorb (any_absorb hm1)⟩
    rw [hex]
    exact GiveUp.exhausted

set_option maxHeartbeats 4000000 in
theorem r_two {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((mkAppNC V).Outcome (dg + 32) x R ra t) .two := by
  xenter hk
  obtain ⟨hsp, hsaved, hdi, hsi, hcx, hdf, hkept, hal, ⟨hok, hvok, hfd, hcd, hlen⟩, ⟨hsa, hva, hra⟩,
    ⟨hsr, hsw⟩, h2⟩ := hpre
  obtain ⟨c0, c1, hcs⟩ : ∃ c0 c1, x.cs = [c0, c1] := by
    match hq : x.cs with
    | [c0, c1] => exact ⟨c0, c1, rfl⟩
    | [] => simp [hq] at h2
    | [_] => simp [hq] at h2
    | _ :: _ :: _ :: _ => simp [hq] at h2
  have hc0m : c0 ∈ x.cs := by rw [hcs]; exact List.mem_cons_self
  have hc1m : c1 ∈ x.cs := by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_singleton_self c1)
  have hj : t.regs.rcx.toBitVec = t.regs.rdx.toBitVec + 2#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have := t.regs.rcx.toBitVec.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  have he0 : cellAt t + BitVec.ofNat 64 (4 * 0) =
      s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 8#64 := by
    rw [cellAt, hsi, hcx, hj]
    bv_omega
  have he1 : cellAt t + BitVec.ofNat 64 (4 * 1) =
      s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64 := by
    rw [cellAt, hsi, hcx, hj]
    bv_omega
  have hcells : (cellAt t ↦₃₂ᵣ* x.cs) =
      ((s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 8#64) ↦₃₂ᵣ c0) ∗
        (((s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64) ↦₃₂ᵣ c1) ∗ emp) := by
    rw [hcs, ConLecheX86.Prove.F9.pointsToWords32RO_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons,
      ConLecheX86.Prove.F9.pointsToWords32RO_nil, ← he1, ← he0]
    congr 2
    simp only [Nat.mul_zero, BitVec.add_zero]
  have hrd0 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 8#64) 4 :=
    he0 ▸ hra.sub (4 * 0) 4 (by omega)
  have hrd1 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - 4#64) 4 :=
    he1 ▸ hra.sub (4 * 1) 4 (by omega)
  have hf32 := (MkApp.kid_facts2 hok hfd).2
  rw [hcells, grant_two _ _ hdg]
  clear he0 he1 hj
  xrun hk
  xcallHe hmk with (⟨x.st, x.img, t.regs.rdi.toBitVec.toNat, c0.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2]
    xnormt
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    bv_omega
  case hdf => exact hdf
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
    rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2]; exact hsa
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8#64)
    exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
  case hargs =>
    refine ⟨hok, hfd, hcd _ hc0m, ?_, ?_⟩
    · show s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat
      rw [hdi]
    · show (BitVec.setWidth 64 c0).toNat = c0.toNat
      rw [BitVec.toNat_setWidth]; have := c0.isLt; omega
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans hsaved.2.2.2.2.1,
      hends.2.2.2.1.trans hsaved.2.2.2.2.2, hends.2.2.2.2.1, kept_trans hkept hends.2.2.2.2.2⟩,
      by first
        | exact any_absorb hm'
        | exact any_absorb (any_absorb hm')
        | exact any_absorb (any_absorb (any_absorb hm'))
        | exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
        | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
        | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))⟩))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [afterCall, MachineData.noMem] at hmk' hgr'
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hcd _ hc0m)
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.wf hef hea hmk'
    have hvok' := hV.app hmk' hok hok' hgr' hvok
    have hss' := step_mkApp (step_refl _ _) hok hmk' hgr' (Store.Ext.refl _) ⟨hfd, hcd _ hc0m⟩
    have hd1 : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have ha32 := (MkApp.kid_facts2 hok' hd1).2
    have hc1d : (st'.decodeE c1.toNat).isSome := by
      obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1 (hcd c1 hc1m)
      rw [ConLecheX86.Link.decodeE_ext hX he']; rfl
    xrun hk
    refine exit_runs fun m hm => ?_
    refine last_jmp hV hdg hmk st' img' s'.regs.rax.toBitVec.toNat c1.toNat _ ?_ rfl ?_
      (by rw [← hsp]; exact hal) ?_ ?_ ?_ hok' hvok' hss' hX hd1 hc1d (StoreAcc2.of_grow hsa hgr') hva
      (by rw [← hsp]; exact ⟨hsr, hsw⟩) ?_ (fun st h => Or.inl h)
    · exact hsp
    · exact hsaved
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = s'.regs.rax.toBitVec.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    · show (BitVec.setWidth 64 c1).toNat = c1.toNat
      rw [BitVec.toNat_setWidth]; have := c1.isLt; omega
    · rw [hcs, List.map_cons, List.map_cons, List.map_nil, mkAppNW_cons _ hmk']
    · show m ⊨ _
      rw [← hsp, hcells, grant_two _ _ hdg]
      rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xnormt
      xsep hm

/-! ## The contract -/

/-- `mk_app_n` meets its contract, on the block form of the code. -/
theorem mkAppN_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) {dg : Nat}
    (hdg : dg + 32 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (mkAppNC V).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V dg x R ra t).runs_label
    (fun | .entry => r_entry hk V dg hdg x R ra t
         | .one => r_one hk V hV dg hdg hmk x R ra t
         | .two => r_two hk V hV dg hdg hmk x R ra t
         | .loop st img n => r_loop hk V hV dg hdg hmk x R ra t st img n)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs,
      hacc, hstk⟩ hmem

theorem mk_app_n_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (mkAppNC V).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") :=
  mkAppN_meets_code (code_eq_text ▸ hk) V hV hdg hmk

end ConLecheX86.F2.Prove.F5.MkAppN
