import ConLecheX86.F2.Prove.F9.Sg.GatesModel
import ConLecheX86.F2.Prove.F9.Sg.CertCode
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Prove.F9.Pin (gH PinsOK)
open ConLecheX86.Prove.Env (CRecOK CRecAt ckOf ListAt EnvAcc EnvCells FuelCell u32At)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## The stack below a prologue -/

/-- What the entry's stack area gives `n` bytes below the entry's `rsp`. -/
structure GStk (lo : BitVec 64) (t : MachineData) (n : Nat) (sp : BitVec 64) : Prop where
  eq : sp = t.regs.rsp.toBitVec - BitVec.ofNat 64 n
  nat : sp.toNat = t.regs.rsp.toBitVec.toNat - n
  top : lo.toNat + n ≤ t.regs.rsp.toBitVec.toNat
  al : sp.toNat % 16 = 0
  area : StackArea lo sp
  rd : RdOK sp (n + 8)
  wr : WrOK sp (n + 8)

theorem g_stk {lo sp : BitVec 64} {t : MachineData} {n : Nat} (hsp : sp = t.regs.rsp.toBitVec - BitVec.ofNat 64 n)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n % 16 = 8) (hsa : StackArea lo t.regs.rsp.toBitVec)
    (hneed : lo.toNat + n + 8 ≤ t.regs.rsp.toBitVec.toNat) : GStk lo t n sp := by
  have hrt := t.regs.rsp.toBitVec.isLt
  have hnn : sp.toNat = t.regs.rsp.toBitVec.toNat - n := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hg := hsa.guard (slack := n) (by lia)
  refine ⟨hsp, hnn, by lia, by lia, ?_, ?_, ?_⟩
  · rw [hsp]; exact hsa.below (n := n) (by lia)
  · rw [hsp]; exact hg.1
  · rw [hsp]; exact hg.2

/-! ## The calls -/

/-- **A call from the frame**: `wpS_callA` with the entry's give-ups. -/
theorem g_call {α β α' β' : Type} {ι : Type} {C : Cuts ι} {n0 : Nat} {sig0 : ASigR A α' β'}
    {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
    {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (a : α) {σ : DS A.C} {g : A.G} {sp : BitVec 64} (F : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (F ∗ R))
    {n : Nat} (hst : GStk x.lo t n sp) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B)
    (hregs : sig.regs ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (callEntry s 0).noMem) (hlo : A.LoOK g x.lo)
    (hneed : x.lo.toNat + (n + (sig.need + 8)) ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : DS A.C) (g' : A.G),
      m ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ = .ok (v, σ') →
      sig.res v σ' (afterCall s s').noMem → A.Grows σ g σ' g' → A.LoOK g' x.lo →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) (afterCall s s')
        (Satisfies (ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗
          (F ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  subst hsp
  refine wpS_callA A hc htgt ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (F ∗ R) hmem hst.al hdf (by rw [h14]; exact h14t)
    (by rw [h15]; exact h15t) hregs hlo ?_ hacc hst.area ?_ ?_
  · have := hst.nat
    show x.lo.toNat + (sig.need + 8) ≤ _
    lia
  · intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm'⟩))
  · intro s' v σ' g' h1 h2 h3 h4
    exact hret s' v σ' g' h1 h2 h3 h4

/-- A run that changes nothing keeps the view. -/
theorem fv_same (hFL : DmCertCheck.FvLiftR A) {σ : DS A.C} {g g' : A.G} (hg : A.Grows σ g σ g') :
    A.fv σ g' = A.fv σ g := core_fv hFL (σ := σ) (σ' := σ) rfl hg

/-- **A call of a pure test from the frame**: the answer is the test's, the state and the view are the same. -/
theorem g_callP {α β α' β' : Type} {ι : Type} {C : Cuts ι} {n0 : Nat} {sig0 : ASigR A α' β'}
    {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
    {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) (hFL : DmCertCheck.FvLiftR A)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (a : α) {σ : DS A.C} {g : A.G} {sp : BitVec 64} (F : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (F ∗ R))
    {n : Nat} (hst : GStk x.lo t n sp) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B)
    (hregs : sig.regs ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (callEntry s 0).noMem) (hlo : A.LoOK g x.lo)
    (hneed : x.lo.toNat + (n + (sig.need + 8)) ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d) {v : β}
    (hm : m ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ = .ok (v, σ))
    (hret : ∀ (s' : MachineData) (g' : A.G), sig.res v σ (afterCall s s').noMem → A.Grows σ g σ g' →
      A.LoOK g' x.lo → A.fv σ g' = A.fv σ g →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) (afterCall s s')
        (Satisfies (ACellsR A x.S x.B x.d σ g' ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗
          (F ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_call hc htgt a F hmem hst hsp hdf h14 h15 h14t h15t hregs hlo hneed hacc ?_
  intro s' v' σ' g' h1 h2 h3 h4
  rw [hm] at h1
  injection h1 with h1
  injection h1 with hv hs
  subst hv; subst hs
  exact hret s' g' h2 h3 h4 (fv_same hFL h3)

/-! ## The slots -/

/-- A load whose fact and access are at hand: the first of several slots read before the next call. -/
macro "xld " h:ident ha:ident : tactic =>
  `(tactic| (refine X86WP.wpS_mov (.rm (.mem X86WP.AddrEq.base_disp $h $ha)) X86WP.WrM.reg32 ?_; clear $h $ha))

/-- A handle that decodes to a name is a live name of a state whose store is well formed. -/
theorem live_of_decN {T : Tables2} (hP : PinsCIR A T) {σ : DS A.C} (hw : (stOR A σ).WF2) {h : Handle} {N : Name}
    (hd : (stOR A σ).decodeN h = some N) : LiveNR A σ h := by
  obtain ⟨v, hv⟩ := DivModPin.node_of_decodeN hd
  have hn := hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hent, -⟩ := hn
  exact ⟨hP.live_mpr σ _ hw ⟨ent, hent⟩, v, hv⟩

omit [XHost] in
/-- A handle with a node is not 0: the entries lie from 1 on. -/
theorem ne_zero_of_node {st : Store} (hw : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) : h ≠ 0 := by
  unfold Store.node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  exact Nat.pos_iff_ne_zero.mp (hw.span h ent he).1

omit [XHost] in
/-- A live handle that decodes is not 0. -/
theorem ne_zero_of_decE {st : Store} (hw : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) : h ≠ 0 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨w, hv⟩ := ConLecheX86.Link.dE_view hE
  exact ne_zero_of_node hw (ConLecheX86.Link.node?_of_viewE hv)

omit [XHost] in
/-- A live handle that is a name is not 0. -/
theorem ne_zero_of_decN {st : Store} (hw : st.WF) {h : Handle} {N : Name} (hd : st.decodeN h = some N) : h ≠ 0 := by
  obtain ⟨v, hv⟩ := DivModPin.node_of_decodeN hd
  exact ne_zero_of_node hw hv

section Slots

variable {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G} {lo : BitVec 64}
  (hlo : A.LoOK g lo) (hA : A.Acc S B) {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {P R : SepProp} (hPA : P ⊢ ACellsR A S B d σ g ∗ R) {r : BitVec 64} (hr : r = S)
include hP hlo hA hPA hr

/-- A slot of the H area as a load, with what the pinned table says of it. -/
theorem rd_slot (i c : Nat) (hi : i < 4096) (hc : c = 8192 + 4 * i)
    (k : ∀ w : BitVec 32, (∃ hs, PinsOK (stOR A σ) hs ∧ hs.getD i 0#32 = w ∧ (stOR A σ).ctx = []) → (stOR A σ).WF2 →
      RdOK (r + BitVec.ofNat 64 c) 4 → MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 w →
      wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  have h1 : P ⊢ A.V S B σ g ∗ (DeclCells S d ∗ R) :=
    entails_trans hPA (entails_trans (sepConj_mono_left (acells_v S B d σ g)) (Entails.of_eq (sepConj_assoc _ _ _)))
  refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V S B σ g) h1 (fun hH => ?_)
  obtain ⟨hs, hp, hacc, hrd⟩ := slots_rd hP hlo hH
  subst hc; subst hr
  exact k _ ⟨hs, hp, rfl, ctx_of_held hP hlo hH⟩ (wf_of_held hP hlo hH) (hacc hA i 1 (by lia)) (hrd P _ i hi h1)

/-- A name's slot. -/
theorem rd_slotN (i c : Nat) (hi : i < 4096) (hc : c = 8192 + 4 * i) {N : Name} (hN : gN gH i = some N)
    (k : ∀ w : BitVec 32, (stOR A σ).decodeN w.toNat = some N → LiveNR A σ w.toNat →
      RdOK (r + BitVec.ofNat 64 c) 4 → MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 w →
      wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine rd_slot hP hlo hA hPA hr i c hi hc (fun w hw hwf h1 h2 => ?_)
  obtain ⟨hs, hp, rfl, -⟩ := hw
  exact k _ (hp.name hN) (live_of_decN hP hwf (hp.name hN)) h1 h2

/-- A term's slot. -/
theorem rd_slotE (i c : Nat) (hi : i < 4096) (hc : c = 8192 + 4 * i) {X : Expr} (hX : gE gH i = some X)
    (k : ∀ w : BitVec 32, (stOR A σ).decodeE w.toNat = some X → LiveER A σ w.toNat →
      RdOK (r + BitVec.ofNat 64 c) 4 → MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 w →
      wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine rd_slot hP hlo hA hPA hr i c hi hc (fun w hw hwf h1 h2 => ?_)
  obtain ⟨hs, hp, rfl, hc0⟩ := hw
  exact k _ (hp.exprC hc0 hX) (live_of_dec hP hwf (hp.exprC hc0 hX)) h1 h2

end Slots

/-- The store of a state whose view the memory holds is well formed. -/
theorem wpS_wf {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G}
    {lo : BitVec 64} (hlo : A.LoOK g lo) {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P R : SepProp} (hPA : P ⊢ ACellsR A S B d σ g ∗ R)
    (k : (stOR A σ).WF2 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  have h1 : P ⊢ A.V S B σ g ∗ (DeclCells S d ∗ R) :=
    entails_trans hPA (entails_trans (sepConj_mono_left (acells_v S B d σ g)) (Entails.of_eq (sepConj_assoc _ _ _)))
  exact ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V S B σ g) h1 (fun hH => k (wf_of_held hP hlo hH))

omit [XHost] in
/-- A 32-bit word from its number. -/
theorem word_ofNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) : BitVec.ofNat 32 n = w := by
  rw [← h]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w.isLt)

/-! ## The pure tests of the environment, called -/

omit [XHost] in
/-- `testq %rax, %rax` found a nonzero answer. -/
theorem resNZ_true {τ : Type} {b : Bool} {σ : τ} {s : MachineData} (h : resNZ b σ s)
    (hz : (s.regs.rax.toBitVec == 0#64) = false) : b = true :=
  h.1 (by simpa using hz)

omit [XHost] in
/-- `testq %rax, %rax` found zero. -/
theorem resNZ_false {τ : Type} {b : Bool} {σ : τ} {s : MachineData} (h : resNZ b σ s)
    (hz : s.regs.rax.toBitVec = 0#64) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd hz (h.2 rfl)

section Tests

variable {α' β' : Type} {ι : Type} {C : Cuts ι} {n0 : Nat} {sig0 : ASigR A α' β'}
  {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
  (hFL : DmCertCheck.FvLiftR A) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
  {s : MachineData} {P : SepProp} {σ : DS A.C} {g : A.G} {sp : BitVec 64} (F : SepProp)
  (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (F ∗ R))
  {n : Nat} (hst : GStk x.lo t n sp) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
  (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
  (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B) (hlo : A.LoOK g x.lo)
  (hneed : x.lo.toNat + (n + 264) ≤ t.regs.rsp.toBitVec.toNat) (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d)
  {env : Env} (hV : EnvOKV (stOR A σ) (A.fv σ g) env)

/-- What a pure test leaves: its answer `res`, and the same state in a grown layout. -/
def TestRet (hx : AArgsR A α') (σ : DS A.C) (g : A.G) (sp : BitVec 64) (F R : SepProp) (env : Env) (s : MachineData)
    (rest : Program) (Q : MachineData → Prop) (E : Int64 → MachineData → Prop) (res : MachineData → Prop) : Prop :=
  ∀ (s' : MachineData) (g' : A.G), res s' → A.Grows σ g σ g' → A.LoOK g' hx.lo →
    A.fv σ g' = A.fv σ g → EnvOKV (stOR A σ) (A.fv σ g') env →
    wpS rest Q E (afterCall s s')
      (Satisfies (ACellsR A hx.S hx.B hx.d σ g' ∗ memRegion hx.lo (sp.toNat - hx.lo.toNat) ∗ (F ∗ R)))

include hFL hmem hst hsp hdf h14 h15 h14t h15t hlo hneed hacc hV

/-- `byte_arr_ok`, `nat_lit_ok`, `str_table_ok`. -/
theorem g_env {f : Env → Bool} {e : Int64} (hc : (envTestA A f).Meets 0 e)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hret : TestRet x σ g sp F R env s rest Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) (resZ (f env) σ)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_callP hc hFL htgt () F hmem hst hsp hdf h14 h15 h14t h15t trivial hlo ?_ hacc (liftC_of (envTestH_eq hV)) ?_
  · show x.lo.toNat + (n + (256 + 8)) ≤ _
    lia
  · intro s' g' h1 h2 h3 h4
    exact hret s' g' h1 h2 h3 h4 (by rw [h4]; exact hV)

/-- `env_find` at a name. -/
theorem g_find {e : Int64} (hc : (findA A).Meets 0 e)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {w : BitVec 32} {N : Name} (hN : (stOR A σ).decodeN w.toNat = some N) (hl : LiveNR A σ w.toNat)
    (hdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 w)
    (hret : TestRet x σ g sp F R env s rest Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0))
      (resNZ (env.find? N).isSome σ)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_callP hc hFL htgt w.toNat (v := (env.find? N).isSome) F hmem hst hsp hdf h14 h15 h14t h15t ⟨?_, hl⟩ hlo ?_
    hacc ?_ ?_
  · show s.regs.rdi.toBitVec.toNat = w.toNat
    rw [hdi]; exact zext_w w
  · show x.lo.toNat + (n + (32 + 8)) ≤ _
    lia
  · show Except.ok (((A.fv σ g).findV (stOR A σ) w.toNat).isSome, σ) = _
    rw [findV_has hV hN]
  · intro s' g' h1 h2 h3 h4
    exact hret s' g' h1 h2 h3 h4 (by rw [h4]; exact hV)

/-- `nat_shape(n, 0, t, 1)`: the constant `n` has no level parameter and the type `t`. -/
theorem g_shape {e : Int64} (hc : (natShapeA A).Meets 0 e) (hw : (stOR A σ).WF)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {w v : BitVec 32} {N : Name} {X : Expr} (hN : (stOR A σ).decodeN w.toNat = some N) (hl : LiveNR A σ w.toNat)
    (hX : (stOR A σ).decodeE v.toNat = some X) (hdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 w)
    (hsi : s.regs.rsi.toBitVec = 0#64) (hdx : s.regs.rdx.toBitVec = BitVec.setWidth 64 v)
    (hcx : s.regs.rcx.toBitVec = 1#64)
    (hret : TestRet x σ g sp F R env s rest Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0))
      (resZ (tyIs X (env.find? N)) σ)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_callP hc hFL htgt ⟨w.toNat, 0, v.toNat, 1⟩ (v := tyIs X (env.find? N)) F hmem hst hsp hdf h14 h15 h14t h15t
    ⟨?_, hl, ?_, Nat.two_pow_pos 32, ?_, v.isLt, ?_, Nat.le_refl 1⟩ hlo ?_ hacc ?_ ?_
  · show s.regs.rdi.toBitVec.toNat = w.toNat
    rw [hdi]; exact zext_w w
  · exact hsi
  · show s.regs.rdx.toBitVec = BitVec.ofNat 64 v.toNat
    rw [hdx]; exact DivModPin.sw_ofNat v
  · exact hcx
  · show x.lo.toNat + (n + (64 + 8)) ≤ _
    lia
  · show Except.ok (natShapeV (stOR A σ) (A.fv σ g) w.toNat 0 v.toNat 1, σ) = _
    rw [natShapeV_tyIs hw hV hN hX]
  · intro s' g' h1 h2 h3 h4
    exact hret s' g' h1 h2 h3 h4 (by rw [h4]; exact hV)

/-- `field0_ok(rdi = T, rsi = p, rdx = B, rcx = 1)`: field 0 of the structure `T` is an application of the constant `B`. -/
theorem g_fieldB {e : Int64} (hc : (field0A A).Meets 0 e)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {w v : BitVec 32} {N : Name} {B : Name} (hN : (stOR A σ).decodeN w.toNat = some N) (hX : (stOR A σ).decodeN v.toNat = some B) {p : Nat} (hp : p < 2 ^ 32)
    (hdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 w) (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 p)
    (hdx : s.regs.rdx.toBitVec = BitVec.setWidth 64 v) (hcx : s.regs.rcx.toBitVec = 1#64)
    (hret : TestRet x σ g sp F R env s rest Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0))
      (resZ (byteFieldOk env N p (appOfConst B)) σ)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_callP hc hFL htgt ⟨w.toNat, N, p, v.toNat, .inl B⟩ F hmem hst hsp hdf h14 h15 h14t h15t
    ⟨?_, hN, hsi, hp, ?_, hcx, hX⟩ hlo ?_ hacc
    (liftC_of (envTestH_eq (f := fun env => byteFieldOk env N p (appOfConst B)) hV)) ?_
  · show s.regs.rdi.toBitVec.toNat = w.toNat
    rw [hdi]; exact zext_w w
  · show s.regs.rdx.toBitVec.toNat = v.toNat
    rw [hdx]; exact zext_w v
  · show x.lo.toNat + (n + (256 + 8)) ≤ _
    lia
  · intro s' g' h1 h2 h3 h4
    exact hret s' g' h1 h2 h3 h4 (by rw [h4]; exact hV)

/-- `field0_ok(rdi = T, rsi = p, rdx = E, rcx = 0)`: field 0 of the structure `T` is the term `E`. -/
theorem g_fieldE {e : Int64} (hc : (field0A A).Meets 0 e)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {w v : BitVec 32} {N : Name} {E : Expr} (hN : (stOR A σ).decodeN w.toNat = some N) (hX : (stOR A σ).decodeE v.toNat = some E) {p : Nat} (hp : p < 2 ^ 32)
    (hdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 w) (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 p)
    (hdx : s.regs.rdx.toBitVec = BitVec.setWidth 64 v) (hcx : s.regs.rcx.toBitVec = 0#64)
    (hret : TestRet x σ g sp F R env s rest Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0))
      (resZ (byteFieldOk env N p (· == E)) σ)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  refine g_callP hc hFL htgt ⟨w.toNat, N, p, v.toNat, .inr E⟩ F hmem hst hsp hdf h14 h15 h14t h15t
    ⟨?_, hN, hsi, hp, ?_, hcx, hX⟩ hlo ?_ hacc
    (liftC_of (envTestH_eq (f := fun env => byteFieldOk env N p (· == E)) hV)) ?_
  · show s.regs.rdi.toBitVec.toNat = w.toNat
    rw [hdi]; exact zext_w w
  · show s.regs.rdx.toBitVec.toNat = v.toNat
    rw [hdx]; exact zext_w v
  · show x.lo.toNat + (n + (256 + 8)) ≤ _
    lia
  · intro s' g' h1 h2 h3 h4
    exact hret s' g' h1 h2 h3 h4 (by rw [h4]; exact hV)

end Tests

/-! ## A found constant's record -/

/-- **The words of a found record as loads**, from the cells `VV`: `rax` its address, `rdx` its list base. The kind
byte, the word offset of the parameter list, the list's count, and the word that a definition's value lies in. -/
def CRd (VV : SepProp) (c : CInfoH) (rax rdx : BitVec 64) : Prop :=
  ∃ (kd : BitVec 8) (lp cnt vl : BitVec 32),
    kd.toNat = ckOf c ∧ cnt.toNat = c.cv.lps.length ∧ (∀ cv v h, c = .defnInfo cv v h → vl.toNat = v) ∧
    RdOK rax 1 ∧ RdOK (rax + 12#64) 4 ∧ RdOK (rax + 20#64) 4 ∧ RdOK (rdx + BitVec.setWidth 64 lp * 8#64) 4 ∧
    ∀ P R : SepProp, (P ⊢ VV ∗ R) →
      MemRd (Satisfies P) rax .W8 kd ∧ MemRd (Satisfies P) (rax + 12#64) .W32 lp ∧
      MemRd (Satisfies P) (rax + 20#64) .W32 vl ∧ MemRd (Satisfies P) (rdx + BitVec.setWidth 64 lp * 8#64) .W32 cnt

omit [XHost] in
theorem fld_hi (w : BitVec 64) : ((w >>> (8 * 4)).setWidth 32).toNat = fld w 32 32 := by
  have := w.isLt
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem fld_lo (w : BitVec 64) : ((w >>> (8 * 0)).setWidth 32).toNat = fld w 0 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem fld_byte (w : BitVec 64) : ((w >>> (8 * 0)).setWidth 8).toNat = fld w 0 8 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The record at word `o` of an area. -/
theorem crd_of {VV Fx : SepProp} {b : BitVec 64} {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (hc : CRecOK ws lim o c) (hlim : lim ≤ ws.length) (hVV : VV ⊢ (b ↦₆₄* ws) ∗ Fx) (hw : WrOK b (8 * ws.length)) :
    CRd VV c (b + BitVec.ofNat 64 (8 * o)) b := by
  have hkind := hc.kind
  obtain ⟨h6, -, hl, -, hk⟩ := hc
  obtain ⟨hl1, hl2, -⟩ := hl
  have hlw : 1 ≤ ConLecheX86.Prove.Env.listWords c.cv.lps.length := by unfold ConLecheX86.Prove.Env.listWords; lia
  obtain ⟨p, hp⟩ : ∃ p, fld (ws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
  rw [hp] at hl1 hl2
  have hplt : p < ws.length := by lia
  have a0 : b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 0 = b + BitVec.ofNat 64 (8 * o) := BitVec.add_zero _
  have a1 : b + BitVec.ofNat 64 (8 * (o + 1)) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (8 * o) + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : b + BitVec.ofNat 64 (8 * (o + 2)) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (8 * o) + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hlp : (BitVec.setWidth 64 ((ws.getD (o + 1) 0#64 >>> (8 * 4)).setWidth 32)) = BitVec.ofNat 64 p := by
    apply BitVec.eq_of_toNat_eq
    have h1 := fld_hi (ws.getD (o + 1) 0#64)
    have h2 : p < 2 ^ 32 := by rw [← hp]; exact Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_setWidth, h1]
    rw [BitVec.toNat_ofNat]
    show fld (ws.getD (o + 1) 0) 32 32 % 2 ^ 64 = p % 2 ^ 64
    rw [hp]
  have a3 : b + BitVec.setWidth 64 ((ws.getD (o + 1) 0#64 >>> (8 * 4)).setWidth 32) * 8#64 =
      b + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 0 := by
    rw [hlp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mod_mul_mod]
    lia
  have hr := X86WP.RdOK.of_wr hw
  refine ⟨(ws.getD o 0#64 >>> (8 * 0)).setWidth 8, (ws.getD (o + 1) 0#64 >>> (8 * 4)).setWidth 32,
    (ws.getD p 0#64 >>> (8 * 0)).setWidth 32, (ws.getD (o + 2) 0#64 >>> (8 * 4)).setWidth 32, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun P R hPV => ?_⟩
  · rw [fld_byte]; exact hkind
  · rw [fld_lo]
    simpa [u32At] using hl2
  · rintro cv v h rfl
    rw [fld_hi]; exact hk.2.1
  · exact hr.sub (8 * o) 1 (by lia)
  · have h := hr.sub (8 * o + 12) 4 (by lia)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at h
  · have h := hr.sub (8 * o + 20) 4 (by lia)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at h
  · rw [a3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hr.sub (8 * p) 4 (by lia)
  · have h1 : P ⊢ (b ↦₆₄* ws) ∗ (Fx ∗ R) :=
      entails_trans hPV (entails_trans (sepConj_mono_left hVV) (Entails.of_eq (sepConj_assoc _ _ _)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := MemRd.of_words64_word (j := o) (o := 0) (w := .W8) h1 (by decide) (by lia)
      rwa [a0] at h
    · have h := MemRd.of_words64_word (j := o + 1) (o := 4) (w := .W32) h1 (by decide) (by lia)
      rwa [a1] at h
    · have h := MemRd.of_words64_word (j := o + 2) (o := 4) (w := .W32) h1 (by decide) (by lia)
      rwa [a2] at h
    · rw [a3]
      exact MemRd.of_words64_word (j := p) (o := 0) (w := .W32) h1 (by decide) hplt

/-- The record where `env_find` left it: in the environment's words or in the overlay's. -/
theorem crd_at {VV F : SepProp} {S : BitVec 64} {st : Store} {V : EnvV} {img : StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (h : CRecAt e c rax rdx) (hVV : VV ⊢ EnvCells S e ∗ F)
    (hw : EnvAcc e) : CRd VV c rax rdx := by
  obtain ⟨X, hX⟩ : ∃ X, X = ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) := ⟨_, rfl⟩
  have hE : EnvCells S e = X ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws) := by
    rw [hX]; unfold EnvCells; ac_rfl
  rw [hE] at hVV
  obtain ⟨o, ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩⟩ := h
  · refine crd_of hc hr.et_le (Fx := X ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws) ∗ F)
      (entails_trans hVV ?_) hw.1
    exact Entails.of_eq (by ac_rfl)
  · refine crd_of hc hr.rt_le (Fx := X ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ F)
      (entails_trans hVV ?_) hw.2.2.2
    exact Entails.of_eq (by ac_rfl)

theorem call_rec {α' β' : Type} {ι : Type} {C : Cuts ι} {n0 : Nat} {sig0 : ASigR A α' β'}
    {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
    {T : Tables2} (hP : PinsCIR A T)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (h : Handle) {σ : DS A.C} {g : A.G} {sp : BitVec 64} (F : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (F ∗ R))
    {n : Nat} (hst : GStk x.lo t n sp) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B)
    (hdi : s.regs.rdi.toBitVec.toNat = h) (hl : LiveNR A σ h) (hlo : A.LoOK g x.lo)
    (hneed : x.lo.toNat + (n + 8) ≤ t.regs.rsp.toBitVec.toNat) (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d)
    (hret : ∀ (s' : MachineData) (g' : A.G) (VV : SepProp), (VV ⊢ A.V x.S x.B σ g') → A.Grows σ g σ g' →
      A.LoOK g' x.lo → A.fv σ g' = A.fv σ g →
      (match (A.fv σ g).findV (stOR A σ) h with
        | none => s'.regs.rax.toBitVec = 0#64
        | some c => s'.regs.rax.toBitVec ≠ 0#64 ∧ CRd VV c s'.regs.rax.toBitVec s'.regs.rdx.toBitVec) →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) (afterCall s s')
        (Satisfies (VV ∗ DeclCells x.S x.d ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (F ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  subst hsp
  have h1 : P ⊢ A.V x.S x.B σ g ∗ (DeclCells x.S x.d ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (F ∗ R)) :=
    entails_trans hmem (entails_trans (sepConj_mono_left (acells_v x.S x.B x.d σ g))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V x.S x.B σ g) h1 (fun hH => ?_)
  obtain ⟨y, Fv, hV, hS, hB, hyst, hyV, hylo, hrep, hqa, hchk, -⟩ := hP.split x.S x.B σ g x.lo hlo hH
  have hQA := hqa hacc.1
  have hnat := hst.nat
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h14y : s.regs.r14.toBitVec = y.S := by rw [h14, h14t, hS]
  have h15y : s.regs.r15.toBitVec = y.B := by rw [h15, h15t, hB]
  obtain ⟨X, hX⟩ : ∃ X, X = T.cells y.S y.tv ∗ ConLecheX86.Prove.F9.PinsC.LimitCell y.S y.lim ∗
      ConLecheX86.Prove.F9.PinsC.HCells y.S y.hs ∗ ConLecheX86.Prove.F9.PinsC.WalkArea y.S y.gen y.wb y.ws ∗
      ConLecheX86.Prove.Store.LitCell y.S y.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells y.S y.num := ⟨_, rfl⟩
  have hQ : ∀ f : Nat, QCells (DivModPin.qf y f) =
      (StoreCells2 y.B y.S y.img ∗ EnvCells y.S y.e ∗ FuelCell y.S f) ∗ X := by
    intro f; rw [hX]; simp only [QCells]; ac_rfl
  refine wpS_callHe (x := ({ st := y.st, V := y.V, img := y.img, e := y.e, n := h, f := y.f } :
      ConLecheX86.F2.Prove.Env.FindArgs))
    (F := X ∗ Fv ∗ DeclCells x.S x.d ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ (F ∗ R))
    htgt hEF (by lia) ?_ hst.al hdf ?_ ?_ ?_ ?_ ?_
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, h14y, h15y]
    refine Entails.trans h1 (Entails.trans (sepConj_mono_left hV) ?_)
    rw [DivModPin.area_call hr8, show QCells y = _ from hQ y.f]
    simp only [emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, ConLecheX86.F2.Prove.Env.FindPre, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨⟨hrep.img, hrep.env, by rw [hyst]; exact hl.2, hdi⟩, hrep.fuel⟩
  · intro s' hres
    simp only [ConLecheX86.F2.Prove.Env.envFindC, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
      memRegion_zero, h14y, h15y] at hres ⊢
    obtain ⟨hfd, -⟩ := hres
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
    obtain ⟨g', hcl, hgr, hfv, hlo'⟩ := hchk (DivModPin.qf y f') (DivModPin.checkStep_qf y hf') (DivModPin.qrep_qf hrep hf')
    refine DivModPin.wpS_weaken ?_ (hret s' g' (QCells (DivModPin.qf y f') ∗ Fv) hcl hgr hlo' hfv ?_)
    · rw [DivModPin.area_call hr8, hQ f']
      simp only [emp_sepConj]
      rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
      exact Entails.of_eq (by ac_rfl)
    · rw [← hyst, ← hyV]
      revert hfd
      rcases y.V.findV y.st h with _ | c
      · intro h; exact h.1
      · intro h
        refine ⟨ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.env h, ?_⟩
        refine crd_at (S := y.S) hrep.env h (F := (StoreCells2 y.B y.S y.img ∗ FuelCell y.S f') ∗ X ∗ Fv) ?_ hQA.2.2.1
        rw [hQ f']
        exact Entails.of_eq (by ac_rfl)
  · intro ra a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm'⟩))
  · simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14y, h15y]
    exact ⟨hQA.1, hQA.2.2.1⟩
  · simp only [Reg64s.get64]
    have ha := hst.area.below (n := 8) (by lia)
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

/-- The open view closed inside the arms' cells. -/
theorem close_v {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G} {VV K : SepProp} (h : VV ⊢ A.V S B σ g) :
    VV ∗ DeclCells S d ∗ K ⊢ ACellsR A S B d σ g ∗ K := by
  refine entails_trans (sepConj_mono_left h) (Entails.of_eq ?_)
  unfold ACellsR; ac_rfl

end

end ConLecheX86.F2.Prove.F9.Sg
