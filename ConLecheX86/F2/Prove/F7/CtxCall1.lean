import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.CtxF2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.OpenRun

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The model from here and from the start -/

/-- **A run that answers from here, where `G'` stands open, is the answer from the start**, with `G` open behind it. -/
def Back {α : Type} (G : List Handle) (c₀ : Except Stop (α × RState)) (G' : List Handle) (c : Except Stop (α × RState)) : Prop :=
  ∀ r σ', c = .ok (r, σ') → σ'.store.ctx = G' → c₀ = .ok (r, putCtx σ' G)

section Back
variable {α : Type} {G G' : List Handle} {c₀ c : Except Stop (α × RState)}

theorem Back.refl (G : List Handle) (c : Except Stop (α × RState)) : Back G c G c := fun r σ' h hG => by
  subst hG; exact h

theorem Back.under {c' : RM α} {σ : RState} (H : Back G c₀ G' c) (h : c = ConLecheX86.F2.Prove.F7.under G' c' σ) (G'' : List Handle) : Back G c₀ G'' (c' σ) := fun r σ' h' _ =>
  H r (putCtx σ' G') (h.trans (under_ok h')) rfl

/-- The end. -/
theorem Back.done (H : Back G c₀ G' c) {r : α} {σ' : RState} (h : c = .ok (r, σ')) (hG : σ'.store.ctx = G') : c₀ = .ok (r, putCtx σ' G) := H r σ' h hG

end Back

/-- What a run adds to the store, seen with `G` open. -/
theorem ext_put {st st₁ st₂ : Store} {G : List Handle} (h : st.Ext (st₁.withCtx G)) (h' : st₁.Ext st₂) : st.Ext (st₂.withCtx G) := h.trans (h'.withCtx G)

/-- A run's own store, seen with what was open before it. -/
theorem ext_self {st st₁ : Store} (h : st.Ext st₁) : st.Ext (st₁.withCtx st.ctx) := by rw [← h.ctx]; exact h

theorem pads_self {st st₁ : Store} {G : List Handle} {i i₁ : StoreImg2} (h : ConLecheX86.F2.Prove.F7.KPadsKept st st₁ i i₁) :
    ConLecheX86.F2.Prove.F7.KPadsKept st (st₁.withCtx G) i i₁ := h

/-- What a run leaves of the pads, seen with `G` open. -/
theorem pads_put {st st₁ st₂ : Store} {G : List Handle} {i i₁ i₂ : StoreImg2} (h : st.Ext (st₁.withCtx G)) (h' : st₁.Ext st₂)
    (hp : ConLecheX86.F2.Prove.F7.KPadsKept st (st₁.withCtx G) i i₁) (hp' : ConLecheX86.F2.Prove.F7.KPadsKept st₁ st₂ i₁ i₂) :
    ConLecheX86.F2.Prove.F7.KPadsKept st (st₂.withCtx G) i i₂ := ConLecheX86.F2.Prove.F7.KPadsKept.trans h (h'.withCtx G) hp hp'

theorem ext_in {st st₁ st₂ : Store} {G G' : List Handle} (h : st.Ext (st₁.withCtx G)) (h' : st₁.Ext (st₂.withCtx G')) : st.Ext (st₂.withCtx G) := h.trans (h'.withCtx G)

theorem pads_in {st st₁ st₂ : Store} {G G' : List Handle} {i i₁ i₂ : StoreImg2} (h : st.Ext (st₁.withCtx G)) (h' : st₁.Ext (st₂.withCtx G'))
    (hp : ConLecheX86.F2.Prove.F7.KPadsKept st (st₁.withCtx G) i i₁) (hp' : ConLecheX86.F2.Prove.F7.KPadsKept st₁ st₂ i₁ i₂) :
    ConLecheX86.F2.Prove.F7.KPadsKept st (st₂.withCtx G) i i₂ := ConLecheX86.F2.Prove.F7.KPadsKept.trans h (h'.withCtx G) hp hp'

theorem live_in {st st₁ : Store} {G : List Handle} {h : Handle} (hl : LiveE st h) (hx : st.Ext (st₁.withCtx G)) : LiveE st₁ h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have h1 : st₁.viewE? h = some v := hx.viewE? hv
  show (st₁.viewE? h).isSome = true
  rw [h1]; rfl

/-! ## Steps on the store alone -/

theorem kept_runW {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} (h : Red.runW f s = .ok (a, s')) (hs : s.strict = false) (d : Nat) :
    Strict.Kept d s s' := by
  obtain ⟨st, -, rfl⟩ := ConLecheX86.Link.liftW_ok.mp (show liftW f s = .ok (a, s') from h)
  exact kept_store hs d st

theorem kept_inst1 {b v c r : Nat} {s s' : RState} (h : Red.inst1F2 b v c s = .ok (r, s')) (hs : s.strict = false) (d : Nat) : Strict.Kept d s s' :=
  kept_runW h hs d

theorem kept_app {f a r : Nat} {s s' : RState} (h : ConLecheX86.Model.M3c.mkAppHF2 f a s = .ok (r, s')) (hs : s.strict = false) (d : Nat) : Strict.Kept d s s' := by
  unfold ConLecheX86.Model.M3c.mkAppHF2 ConLecheX86.Model.mkEF2 at h
  obtain ⟨st, -, rfl⟩ := ConLecheX86.Link.liftW_ok.mp h
  exact kept_store hs d st

/-! ## The call -/

section Call
variable (V : KView) [XHost]

/-- **A call of `ctx_open` with the next variable of the nest `vs`** (`first` where it is the first one). -/
theorem wpS_ctxOpen {nd : Nat} (hfree : CtxFree V) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ctxOpenC V nd).Meets 0 f) (y : KArgs V OA) {d₀ : Nat} {vs : List Handle} (hN : NestAt y.σ d₀ vs) (hd : y.a.d = d₀ + vs.length) (hf : y.a.first = true ↔ vs = [])
    (hmem : P ⊢ KAt V y y.x y.φ emp s.regs.rsp.toBitVec F) (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : OA.regs y.σ y.a (callEntry s 0).noMem) (hrep : KRep V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat) (hacc : KAcc V y.S y.B y.x) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ₁ σ' : RState) (x' : KImg V) (φ' : Nat), σ' = putCtx σ₁ (ctxAt y.a.d v y.σ.store.ctx) →
      (∀ {α : Type} (body : Handle → RM α), withOpenF2 y.a.d y.a.T body y.a.first y.σ = under y.σ.store.ctx (body v) σ') → y.a.d < 2 ^ 29 →
      (afterCall s s').regs.rax.toBitVec.toNat = v → LiveE σ'.store v → (∃ k, σ'.store.viewE? v = some (.fvar k y.a.T)) → NestAt σ' d₀ (vs ++ [v]) →
      Strict.Kept y.a.d y.σ σ' → KRep V y.fe x' σ' → KGeom V y.x x' → y.σ.store.Ext (σ'.store.withCtx y.σ.store.ctx) → φ' ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x' φ' emp s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hop := openOK_opF2
  have hs := hfree.strict hrep
  have hw : y.σ.store.WF2 := hrep.1.wf2
  have hT : (y.σ.store.viewE? y.a.T).isSome := hregs.2.2.2
  refine wpS_callKF V htgt (show (ctxOpenK V opF2 nd).Meets 0 f from hc) y hmem h14 h15 hregs trivial ?_ hrep htop htop hlo hneed hacc trivial harea hal hdf ?_ hend
  · show AfterOne y.σ y.a.d y.a.first
    rw [hd]
    exact hN.afterOne fun h he => by rw [hf.2 he] at h; exact nomatch h
  · intro s' v σ₁ x' φ' hm hres hrep' hg hx hφ hp
    have hm' : openC opF2 y.a.d y.a.T y.a.first y.σ = .ok (v, σ₁) := hm
    obtain ⟨h29, -, st, k, -, -, hv, -, -, e⟩ := hop.openC hw hT hm'
    have hvw : σ₁.store.viewE? v = some (.fvar k y.a.T) := by rw [e, nameS_store]; exact hv
    refine hret s' v σ₁ _ x' φ' rfl (fun body => withOpenF2_eq hs hw hT hm') h29 hres.1 hres.2 ⟨k, hvw⟩ ?_ ?_ (hfree.rep _ hrep') hg ?_ hφ hp
    · exact (hN.next hop hs hw hT (by rw [← hd]; exact hm') hf.1).putCtx _
    · have h1 := hop.kept hs hw hT hm'
      exact ⟨h1.1, h1.2, h1.3⟩
    · show y.σ.store.Ext (σ₁.store.withCtx y.σ.store.ctx)
      rw [← hx.ctx]; exact hx

end Call

end ConLecheX86.F2.Prove.F7
