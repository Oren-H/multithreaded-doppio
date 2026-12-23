import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.Env.TestText
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StrOfList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The code -/

def b0 : Program := ⸨prog|
str_of_list_expand:
    cmpb $10, 0(%r15,%rdi,4)
    jne str_of_list_expand__none
    cmpb $5, 0(%r15,%rsi,4)
    jne str_of_list_expand__none
    cmpl $0, 12(%r15,%rdi,4)
    jne str_of_list_expand__none
    movl 4(%r15,%rsi,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne str_of_list_expand__none
    movl 8(%r15,%rax,4), %ecx
    cmpl 8260(%r14), %ecx
    jne str_of_list_expand__none
    movl 12(%r15,%rax,4), %ecx
    cmpq $0, 8(%r15,%rcx,4)
    jne str_of_list_expand__none
    pushq %rbx
    movl 8(%r15,%rdi,4), %ebx
    callq of_list_on
    testl %eax, %eax
    je str_of_list_expand__pop
    movq %rbx, %rdi
    popq %rbx
    jmp str_lit_to_ctor⸩

def b1 : Program := ⸨prog|
str_of_list_expand__pop:
    popq %rbx⸩

def b2 : Program := ⸨prog|
str_of_list_expand__none:
    xorl %eax, %eax
    retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The model's run -/

section Model

variable {fe : EnvV} {σ σ₁ : RState} {a b : Handle}

theorem view_run {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]
  rfl

theorem lsLen_run {h : Handle} {L : Nat} (hl : σ.store.lsLen? h = some L) : Red.lsLen h σ = .ok (L, σ) := by
  unfold Red.lsLen Red.readS
  rw [RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hl]
  rfl

theorem exp_notstr {va vb : NodeE} (hva : σ.store.viewE? a = some va) (hvb : σ.store.viewE? b = some vb)
    (h : ∀ w, va ≠ .strLit w) : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  unfold Red.strOfListExpandHF2
  rw [RM.bind_ok (view_run hva), RM.bind_ok (view_run hvb)]
  cases va <;> first | exact absurd rfl (h _) | rfl

theorem exp_notapp {w : Nat} {vb : NodeE} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some vb) (h : ∀ f x, vb ≠ .app f x) :
    Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  unfold Red.strOfListExpandHF2
  rw [RM.bind_ok (view_run hva), RM.bind_ok (view_run hvb)]
  cases vb <;> first | exact absurd rfl (h _ _) | rfl

theorem exp_app {w : Nat} {f y : Handle} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) :
    Red.strOfListExpandHF2 fe a b σ = (if w < byteMark then do
      match ← Red.view f with
      | .const c us =>
        if c == fe.wk.get .stringOfListName then do
          if (← Red.lsLen us) = 0 then do
            if ← Red.ofListOnHF2 fe then do
              let x ← Red.strLitToCtorF2 (← Red.strOf w)
              pure (some x)
            else pure none
          else pure none
        else pure none
      | _ => pure none
    else pure none : RM (Option Handle)) σ := by
  unfold Red.strOfListExpandHF2
  rw [RM.bind_ok (view_run hva), RM.bind_ok (view_run hvb)]
  rfl

theorem exp_byte {w : Nat} {f y : Handle} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : ¬ w < byteMark) :
    Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  rw [exp_app hva hvb, ite_eq_right hw]; rfl

theorem exp_notconst {w : Nat} {f y : Handle} {vf : NodeE} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some vf)
    (h : ∀ c us, vf ≠ .const c us) : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  rw [exp_app hva hvb, ite_eq_left hw, RM.bind_ok (view_run hvf)]
  cases vf <;> first | exact absurd rfl (h _ _) | rfl

theorem exp_name {w : Nat} {f y c us : Handle} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some (.const c us))
    (h : c ≠ fe.wk.get .stringOfListName) : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  rw [exp_app hva hvb, ite_eq_left hw, RM.bind_ok (view_run hvf)]
  simp only [beq_eq_false_iff_ne.mpr h]; rfl

theorem exp_lvl {w : Nat} {f y c us : Handle} {L : Nat} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some (.const c us))
    (hc : c = fe.wk.get .stringOfListName) (hl : σ.store.lsLen? us = some L) (hL : L ≠ 0) :
    Red.strOfListExpandHF2 fe a b σ = .ok (none, σ) := by
  rw [exp_app hva hvb, ite_eq_left hw, RM.bind_ok (view_run hvf)]
  simp only [beq_iff_eq.mpr hc, if_true]
  rw [RM.bind_ok (lsLen_run hl), ite_eq_right hL]; rfl

/-- The six tests passed: the guard, then the constructor term. -/
theorem exp_go {w : Nat} {f y c us : Handle} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some (.const c us))
    (hc : c = fe.wk.get .stringOfListName) (hl : σ.store.lsLen? us = some 0) :
    Red.strOfListExpandHF2 fe a b σ = (do
      if ← Red.ofListOnHF2 fe then do
        let x ← Red.strLitToCtorF2 (← Red.strOf w)
        pure (some x)
      else pure none : RM (Option Handle)) σ := by
  rw [exp_app hva hvb, ite_eq_left hw, RM.bind_ok (view_run hvf)]
  simp only [beq_iff_eq.mpr hc, if_true]
  rw [RM.bind_ok (lsLen_run hl), ite_eq_left rfl]

theorem exp_off {w : Nat} {f y c us : Handle} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some (.const c us))
    (hc : c = fe.wk.get .stringOfListName) (hl : σ.store.lsLen? us = some 0)
    (ho : Red.ofListOnHF2 fe σ = .ok (false, σ₁)) : Red.strOfListExpandHF2 fe a b σ = .ok (none, σ₁) := by
  rw [exp_go hva hvb hw hvf hc hl, RM.bind_ok ho]; rfl

theorem exp_on {w : Nat} {f y c us v : Handle} {σ₂ : RState} {eg : Bool} (hva : σ.store.viewE? a = some (.strLit w))
    (hvb : σ.store.viewE? b = some (.app f y)) (hw : w < byteMark) (hvf : σ.store.viewE? f = some (.const c us))
    (hc : c = fe.wk.get .stringOfListName) (hl : σ.store.lsLen? us = some 0)
    (ho : Red.ofListOnHF2 fe σ = .ok (true, σ₁)) (hs : strLitM ⟨w⟩ fe eg σ₁ = .ok (v, σ₂)) :
    Red.strOfListExpandHF2 fe a b σ = .ok (some v, σ₂) := by
  rw [exp_go hva hvb hw hvf hc hl, RM.bind_ok ho]
  have hs' : (Red.strOf w >>= Red.strLitToCtorF2) σ₁ = .ok (v, σ₂) := hs
  show (Red.strOf w >>= fun s => Red.strLitToCtorF2 s >>= fun x => pure (some x)) σ₁ = _
  rw [← bind_assoc, RM.bind_ok hs']; rfl

end Model

/-! ## The nodes the tests read -/

/-- The tag byte of a live node, as `cmpb` reads it. -/
theorem tag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : BitVec.setWidth 8 (ws.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h32 := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 har hv
  have hlt := ConLecheX86.F2.Prove.F7.QuickDefeq.tagOf_lt (.e v)
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h32
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
  omega

theorem tag_is {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat} (hc : c < 32) (hb : BitVec.setWidth 8 (ws.getD h 0#32) = BitVec.ofNat 8 c) :
    tagOf (.e v) = c := by
  have hlt := ConLecheX86.F2.Prove.F7.QuickDefeq.tagOf_lt (.e v)
  rw [tag8 har hv] at hb
  have := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem tag_not {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat}
    (hb : (BitVec.setWidth 8 (ws.getD h 0#32) == BitVec.ofNat 8 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  rw [tag8 har hv, he] at hb
  simp at hb

/-- A `movl` of a unit, zero-extended. -/
theorem zxu {w : BitVec 32} {c : Nat} (h : w.toNat = c) : (BitVec.setWidth 64 w).toNat = c := by
  have hlt := w.isLt
  rw [BitVec.toNat_setWidth, h]
  omega

/-- An app node: its function is live and below `2^32`, and unit `h + 1` holds it. -/
theorem app_read {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f y : Handle}
    (hv : st.viewE? h = some (.app f y)) :
    (st.viewE? f).isSome ∧ (@LT.lt Nat instLTNat f (2 ^ 32)) ∧ (img.us.getD (h + 1) 0#32).toNat = f := by
  obtain ⟨-, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hf32 : @LT.lt Nat instLTNat f (2 ^ 32) := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewE hvf)).2
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : img.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 y := hf
  exact ⟨hlf, hf32, ConLecheX86.Prove.Store.unit_nat hf'.1 hf32⟩

/-- A const node: the level list is there, units `h + 2`, `h + 3` hold the name and the level list. -/
theorem const_read {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h nm us : Handle}
    (hv : st.viewE? h = some (.const nm us)) :
    (∃ l, st.viewLs? us = some l) ∧ (@LT.lt Nat instLTNat us (2 ^ 32)) ∧ (img.us.getD (h + 2) 0#32).toNat = nm ∧
      (img.us.getD (h + 3) 0#32).toNat = us ∧ h + 4 ≤ img.us.length := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  have h0 := ConLecheX86.Link.decodeE_of_view hok.wf hv
  rw [hE] at h0
  obtain ⟨N, U, hN, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm
  have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by
    have hinv := ConLecheX86.Link.decodeN_inv hN
    have hw : ∃ w, st.viewN? nm = some w := by
      cases N with
      | anonymous => exact ⟨_, hinv⟩
      | str _ _ => obtain ⟨_, _, hv', -⟩ := hinv; exact ⟨_, hv'⟩
      | num _ _ => obtain ⟨_, hv', -⟩ := hinv; exact ⟨_, hv'⟩
    obtain ⟨w, hw⟩ := hw
    exact (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewN hw)).2
  have hls : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hU
    split at hU
    · next w hw => exact ⟨w, hw⟩
    · exact absurd hU (by simp)
  obtain ⟨l, hl⟩ := hls
  have hus32 : @LT.lt Nat instLTNat us (2 ^ 32) := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hl)).2
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : u64At img.us (h + 2) = pack nm us := hf
  obtain ⟨hu2, hu3⟩ := ConLecheX86.Prove.Store.u64At_pack hf' hnm32 hus32
  have hu3' : img.us.getD (h + 3) 0 = BitVec.ofNat 32 us := hu3
  have hsp := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.1
  have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hsp
  exact ⟨⟨l, hl⟩, hus32, ConLecheX86.Prove.Store.unit_nat hu2 hnm32, ConLecheX86.Prove.Store.unit_nat hu3' hus32,
    by simp only [handle_eq] at hsp ⊢; omega⟩

/-- A level-list node: the 64-bit word at unit `h + 2` is its count. -/
theorem ls_read {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    h + 4 ≤ img.us.length ∧ us.length < 2 ^ 33 ∧ u64At img.us (h + 2) = BitVec.ofNat 64 us.length := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hv)
  have hsp := hok.wf2.span h ent he
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hw : ent.node.units = 2 * (2 + (us.length + 1) / 2) := by
    rw [hn]; first | rfl | simp [Node.units, Node.small, Node.words]
  rw [hw] at hsp
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧ _ := hf
  simp only [handle_eq] at hsp ⊢
  exact ⟨by omega, by omega, hf'.1⟩

/-- A literal node: word 1's two units, and room for four units. -/
theorem lit_read {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {w : Nat}
    (hv : st.viewE? h = some (.strLit w)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 (litKid w) ∧
      img.us.getD (h + 3) 0#32 = (if w < byteMark then 0#32 else 1#32) ∧ h + 4 ≤ img.us.length := by
  obtain ⟨-, -, hw33⟩ := ConLecheX86.F2.Store.lit_bounds hok.wf2 hv
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : u64At img.us (h + 2) = pack w 0 := hf
  have hsp := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.1
  have hu8 : 4 ≤ (Node.e (NodeE.strLit w)).units := by simp [Node.units, Node.small, Node.words]
  exact ⟨ConLecheX86.F2.Store.lit_lo hf', ConLecheX86.F2.Store.lit_hi hf' hw33,
    by simp only [handle_eq] at hsp ⊢; omega⟩

/-- A string literal's bytes are a string of the store. -/
theorem lit_str {st : Store} (hwf : st.WF) {h : Handle} {w : Nat} (hv : st.viewE? h = some (.strLit w))
    (hw : w < byteMark) : (st.viewS? w).isSome := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  simp only [ite_eq_left hw] at hd
  simpa only [Store.decodeS, Option.isSome_map] using hd

/-! ## The tail jump's outcome -/

section Out

variable [XHost] {V : KView}

/-- **A tail jump from one function in the knot form to another**: the callee was entered at `s` with the stack
pointer, the callee-saved registers and `Kept` of the call `t`, at a later model state; what it answers there gives
the caller's answer (`hmdl`). -/
theorem out_tail {α β γ δ : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat}
    {sig' : ConLecheX86.Prove.F7.KSig γ δ} {m' : γ → EnvV → Bool → RM δ} {n' : Nat} {x : KArgs V α} {a' : γ}
    {σ1 : RState} {x1 : KImg V} {φ1 : Nat} {F : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (hxc : sig.xcells x.a = emp) (hxc' : sig'.xcells a' = emp)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (hgeo0 : KGeom V x.x x1) (hext0 : x.σ.store.Ext σ1.store) (hφ0 : φ1 ≤ x.φ)
    (hpk0 : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img)
    (hmdl : ∀ v σ' s', m' a' x.fe x.e σ1 = .ok (v, σ') → sig'.res v σ' s' →
      ∃ v', m x.a x.fe x.e x.σ = .ok (v', σ') ∧ sig.res v' σ' s')
    (h : (rmC V sig' m' n').Outcome 0 ⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, a'⟩ F ra s st) :
    (rmC V sig m n).Outcome 0 x F ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : ∀ mm : DataMem,
      Satisfies ((rmC V sig' m' n').post ⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, a'⟩ s.noMem st.data.noMem ∗ F)
        mm → Satisfies ((rmC V sig m n).post x t.noMem st.data.noMem ∗ F) mm := by
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmC, sepExists_sepConj_left] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩, hh1⟩ := hh1
    obtain ⟨v', hrun', hres''⟩ := hmdl v σ' _ hrun hres'
    refine ⟨hh, ?_, hh2⟩
    rw [hxc', hsp] at hh1
    have hassoc : (KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ F) ⊢
        ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ sig.xcells x.a ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ F) := by rw [hxc]; xent
    exact (sepConj_mono_left (Entails.sepExists_right v' (Entails.sepExists_right σ'
      (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨hrun', hres'', hrep, hgeo0.trans hgeo, hext0.trans hext, Nat.le_trans hle hφ0,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hpk0 hext_pk⟩)))))) hh (hassoc hh hh1)
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

end Out

/-! ## The regions -/

section Region

variable [XHost] (V : KView)

inductive Cut (V : KView)
  | entry
  /-- the answer 0, at the state reached -/
  | no (σ : RState) (xi : KImg V) (φ : Nat)

/-- The memory at both cuts, `rsp` the entry's. -/
def Mem (x : KArgs V HH) (R : SepProp) (ra : Int64) (r : BitVec 64) (xi : KImg V) (φ : Nat) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B xi ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
    ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)

def cuts (nd : Nat) (x : KArgs V HH) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "str_of_list_expand" | .no .. => "str_of_list_expand__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (strExpK V nd).args x s ∧ (strExpK V nd).acc x s
    | .no σ xi φ => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        StackArea x.lo t.regs.rsp.toBitVec ∧
        Red.strOfListExpandHF2 x.fe x.a.a x.a.b x.σ = .ok (none, σ) ∧ KRep V x.fe xi σ ∧ KGeom V x.x xi ∧
        x.σ.store.Ext σ.store ∧ φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img xi.img
  mem
    | .entry => fun s => SepProp.Satisfies (Mem V x R ra s.regs.rsp.toBitVec x.x x.φ)
    | .no _ xi φ => fun s => SepProp.Satisfies (Mem V x R ra s.regs.rsp.toBitVec xi φ)
  meas
    | .entry => fun _ => 1
    | .no .. => fun _ => 0

theorem r_no {k : Nat} (hk : XInfixAt code k) (nd : Nat) (x : KArgs V HH) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V nd x R ra t).Region ((strExpK V nd).Outcome 0 x R ra t) (.no σ xi φ) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, harea, hrun, hrep, hgeo, hext, hφ, hpk⟩ := hpre
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within_wr harea.2.2 (by
    have h1 := harea.1; have h2 := harea.2.1; rw [hsp]; simp only [BitVec.toNat_sub]; omega)
  simp only [Mem] at hmem ⊢
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V none σ xi φ (by rw [hsp]) (by first | rfl | exact hdf) hsaved hkept
    ⟨hrun, rfl, hrep, hgeo, hext, hφ, hpk⟩ ?_
  rw [← hsp]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

set_option hygiene false in
local macro "to_no " h:term : tactic => `(tactic| (
  xcut (.no x.σ x.x x.φ)
  · exact ⟨hsp, hsaved, hdf, hkept, hareaT, $h, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
      Nat.le_refl _, fun _ _ _ => rfl⟩
  · simp only [Mem, KCells, StoreCells2]; rw [← h14, ← h15]; xsep hm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {no ns nd : Nat} (hno : no + 16 ≤ nd) (hns : ns ≤ nd)
    (hol : (ofListOnK V no).Meets 0 (Kraken.Labels.label! "of_list_on"))
    (hstr : (strLitK V ns).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor"))
    (hwk : ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)), V.hOK fe st hs →
      hs.length = 4096 ∧ (hs.getD 17 0#32).toNat = fe.wk.get .stringOfListName)
    (x : KArgs V HH) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nd x R ra t).Region ((strExpK V nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hareaT : StackArea x.lo t.regs.rsp.toBitVec := by rw [← hsp]; exact harea
  have hok := hrep.1
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlb
  obtain ⟨-, -, -, hau, ha32⟩ := live_facts2 hok hva
  obtain ⟨-, -, -, hbu, hb32⟩ := live_facts2 hok hvb
  have hau3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e va)
  have hbu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e vb)
  have hBw : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
  obtain ⟨hhlen, hh17⟩ := hwk x.fe x.σ.store x.x.hs hrep.2.2.2.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
  have hia : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by rw [hdi]; omega
  have hib : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by rw [hsi]; omega
  have htA := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hok.arena hva
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrunH hk
  ·
    rename_i h
    rw [hdi] at h
    have ht := tag_not (c := 10) hok.arena hva h
    to_no (exp_notstr hva hvb (by rintro w rfl; exact ht rfl))
  ·
    rename_i h1 h
    rw [hdi] at h1
    rw [hsi] at h
    have ht1 := tag_is hok.arena hva (by decide : 10 < 32) h1
    have ht := tag_not (c := 5) hok.arena hvb h
    obtain ⟨w, rfl⟩ : ∃ w, va = .strLit w := by cases va <;> first | exact ⟨_, rfl⟩ | simp [tagOf] at ht1
    to_no (exp_notapp hva hvb (by rintro f y rfl; exact ht rfl))
  rename_i h1 h
  rw [hdi] at h1
  rw [hsi] at h
  have ht1 := tag_is hok.arena hva (by decide : 10 < 32) h1
  have ht2 := tag_is hok.arena hvb (by decide : 5 < 32) h
  obtain ⟨w, rfl⟩ : ∃ w, va = .strLit w := by cases va <;> first | exact ⟨_, rfl⟩ | simp [tagOf] at ht1
  obtain ⟨f, y, rfl⟩ : ∃ f y, vb = .app f y := by cases vb <;> first | exact ⟨_, _, rfl⟩ | simp [tagOf] at ht2
  obtain ⟨hlo, hhi, hw4⟩ := lit_read hok hva
  obtain ⟨hlf, hf32, hfu⟩ := app_read hok hvb
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.1 hlf
  obtain ⟨-, -, -, hfl, -⟩ := live_facts2 hok hvf
  have hfu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e vf)
  have hia3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by rw [hdi]; exact hw4
  have hib1 : s.regs.rsi.toBitVec.toNat + 1 < x.x.img.us.length := by rw [hsi]; omega
  have hrax : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hsi]; exact zxu hfu
  have hfi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat <
      x.x.img.us.length := by
    rw [hrax]; omega
  xrunH hk
  ·
    rename_i h
    rw [hdi, hhi] at h
    have hw : ¬ w < byteMark := fun hlt => by rw [ite_eq_left hlt] at h; exact absurd h (by decide)
    to_no (exp_byte hva hvb hw)
  ·
    rename_i hk0 h
    rw [hdi, hhi] at hk0
    have hw : w < byteMark := by
      by_cases hlt : w < byteMark
      · exact hlt
      · rw [ite_eq_right hlt] at hk0; exact absurd hk0 (by decide)
    rw [hrax] at h
    have ht := tag_not (c := 4) hok.arena hvf h
    to_no (exp_notconst hva hvb hw hvf (by rintro c us rfl; exact ht rfl))
  ·
    rename_i hk0 h4 h
    rw [hdi, hhi] at hk0
    have hw : w < byteMark := by
      by_cases hlt : w < byteMark
      · exact hlt
      · rw [ite_eq_right hlt] at hk0; exact absurd hk0 (by decide)
    rw [hrax] at h4 h
    have ht4 := tag_is hok.arena hvf (by decide : 4 < 32) h4
    obtain ⟨c, us, rfl⟩ : ∃ c us, vf = .const c us := by
      cases vf <;> first | exact ⟨_, _, rfl⟩ | simp [tagOf] at ht4
    obtain ⟨-, -, hnm, -, -⟩ := const_read hok hvf
    have hc : c ≠ x.fe.wk.get .stringOfListName := fun he => by
      have : x.x.img.us.getD (f + 2) 0#32 = x.x.hs.getD 17 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [hnm, hh17, he]
      rw [this, beq_self_eq_true] at h; exact Bool.noConfusion h
    to_no (exp_name hva hvb hw hvf hc)
  rename_i hk0 h4 hname
  rw [hdi, hhi] at hk0
  have hw : w < byteMark := by
    by_cases hlt : w < byteMark
    · exact hlt
    · rw [ite_eq_right hlt] at hk0; exact absurd hk0 (by decide)
  rw [hrax] at h4 hname
  have ht4 := tag_is hok.arena hvf (by decide : 4 < 32) h4
  obtain ⟨c, us, rfl⟩ : ∃ c us, vf = .const c us := by
    cases vf <;> first | exact ⟨_, _, rfl⟩ | simp [tagOf] at ht4
  obtain ⟨⟨l, hl⟩, hus32, hnm, hlv, hf4⟩ := const_read hok hvf
  have hc : c = x.fe.wk.get .stringOfListName := by rw [← hnm, hname, hh17]
  obtain ⟨hus4, hl33, hcnt⟩ := ls_read hok hl
  have hlen : x.σ.store.lsLen? us = some l.length := by
    unfold Store.lsLen?; rw [hl]; rfl
  have hf3 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 3 <
      x.x.img.us.length := by rw [hrax]; simp only [handle_eq] at hf4 ⊢; omega
  have hrcx : (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64
      (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat = us := by
    rw [hrax]; exact zxu hlv
  have hus3 : (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64
      (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 3 < x.x.img.us.length := by
    rw [hrcx]; simp only [handle_eq] at hus4 ⊢; omega
  xstep 1
  xstep 1
  xstep 1
  ·
    rename_i h
    rw [hrcx, hcnt] at h
    have hL : l.length ≠ 0 := fun he => by rw [he] at h; exact absurd h (by decide)
    to_no (exp_lvl hva hvb hw hvf hc hlen hL)
  rename_i hz
  rw [hrcx, hcnt] at hz
  have hL0 : l.length = 0 := by
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [hL0] at hlen
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [memRegion_split_below (n := 8) h8]
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hia2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hrbx : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = w := by
    rw [hdi, hlo, show litKid w = w by unfold litKid; exact ite_eq_left hw]
    apply zxu
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hw
  xrunH hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hol (Nat.le_refl _)) with
    (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ()⟩ : KArgs V Unit) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← h14, ← h15, hr8]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => trivial
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + no + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have ho1 : Red.ofListOnHF2 x.fe x.σ = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hΦ1 : φ1 ≤ x.φ := hφ1
    have hP1 : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img := hpk1
    xrunH hk
    ·
      rename_i hb
      have hv0 := resB_true hres1 hb
      subst hv0
      have hva1 := hX1.viewE? hva
      refine ConLecheX86.F2.Prove.F7.IotaB.ISpine.exitS_tail hstr
        (x := (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨w⟩⟩ : KArgs V N1)) (R := R) (ra := ra)
        (by omega) ?_ hal (by first | rfl | exact hdf) ?_ ?_ ?_ ?_
      ·
        refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
        simp only [strLitK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero, memRegion_zero,
          emp_sepConj, Reg64s.get64]
        rw [memRegion_split_below (n := 8) h8, hr8]
        xent
      · refine ⟨h14, h15, ⟨?_, lit_str hrep1.1.wf hva1 hw⟩, hrep1, Nat.le_trans hΦ1 hφt, Nat.le_trans hΦ1 hφt, hlim, ?_⟩
        · show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat % 2 ^ 32 = w
          rw [hrbx]; exact Nat.mod_eq_of_lt hw
        · show x.lo.toNat + ns ≤ s.regs.rsp.toBitVec.toNat
          omega
      · exact ⟨hacc.of_geom hG1, trivial, harea⟩
      · exact harea.guard (slack := 0) (by omega)
      · intro mm st _ hout
        refine Or.inl (out_tail (n' := fuelTop) rfl rfl (by rw [← hsp]) hsaved hkept hG1 hX1 hΦ1 hP1 ?_ hout)
        intro v σ' s' hrun hres'
        exact ⟨some v, exp_on hva hvb hw hvf hc hlen ho1 hrun, hres'⟩
    ·
      rename_i hb
      have hv0 := resB_false hres1 hb
      subst hv0
      xcut (.no σ1 x1 φ1)
      · exact ⟨hsp, hsaved, by first | rfl | exact hdf, hkept, hareaT, exp_off hva hvb hw hvf hc hlen ho1, hrep1, hG1,
          hX1, hΦ1, hP1⟩
      · have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
        simp only [Mem]
        rw [memRegion_split_below (n := 8) h8]
        rw [hr8] at hm'
        xsep hm'

/-- **`str_of_list_expand` meets its contract** on every host that holds its code, at every placement, when the code at
its two callees meets theirs (stack use `no` and `ns` below `rsp`) and the view's fixed slot 17 holds the handle of
`String.ofList`. -/
theorem str_of_list_expand_meets_code {k : Nat} (hk : XInfixAt code k) {no ns nd : Nat} (hno : no + 16 ≤ nd)
    (hns : ns ≤ nd)
    (hol : (ofListOnK V no).Meets 0 (Kraken.Labels.label! "of_list_on"))
    (hstr : (strLitK V ns).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor"))
    (hwk : ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)), V.hOK fe st hs →
      hs.length = 4096 ∧ (hs.getD 17 0#32).toNat = fe.wk.get .stringOfListName) :
    (strExpK V nd).Meets 0 (Kraken.Labels.label! "str_of_list_expand") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [strExpK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V nd x R ra t).runs_label
    (fun
      | .entry => r_entry V hk hno hns hol hstr hwk x R ra t
      | .no σ xi φ => r_no V hk nd x R ra t σ xi φ) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- The blocks are the text's: the first function of `str_of_list.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version14.fn.str_of_list =
    ConLecheX86.Text.Version14.fn.str_of_list.take 0 ++ (code ++ ConLecheX86.Text.Version14.fn.str_of_list.drop 29) := by
  rfl

/-- **`str_of_list_expand`, the pinned text, meets its contract**: at every placement of `str_of_list.s`, given the
contracts of `of_list_on` and `str_lit_to_ctor` and the view's law of slot 17. -/
theorem str_of_list_expand_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.str_of_list k) {no ns nd : Nat}
    (hno : no + 16 ≤ nd) (hns : ns ≤ nd)
    (hol : (ofListOnK V no).Meets 0 (Kraken.Labels.label! "of_list_on"))
    (hstr : (strLitK V ns).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor"))
    (hwk : ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)), V.hOK fe st hs →
      hs.length = 4096 ∧ (hs.getD 17 0#32).toNat = fe.wk.get .stringOfListName) :
    (strExpK V nd).Meets 0 (Kraken.Labels.label! "str_of_list_expand") :=
  str_of_list_expand_meets_code V (ConLecheX86.F2.Prove.Env.Tests.placed_mid code_eq_text hk) hno hns hol hstr hwk

end Region

end ConLecheX86.F2.Prove.F7.StrOfList
