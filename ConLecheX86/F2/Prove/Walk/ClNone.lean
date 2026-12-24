import ConLecheX86.F2.Prove.Walk.ClModel
import ConLecheX86.F2.Prove.Walk.CtxGoC

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Ctx (VarOf Stands CtxTab CtxPlaces cwd)

/-- **A part stands three units below the whole, or more.** -/
theorem kid3 {st : Store} (hwf : st.WF2) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) {e : Nat} (he : e ∈ (Node.e v).kids) (hd : (st.decodeE e).isSome) : e + 3 ≤ h := by
  have hlt : e < h := hwf.toWF.kids_lt (node?_of_viewE hv) e he
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  obtain ⟨e1, h1, h2⟩ := node?_eq_some (node?_of_viewE hw)
  obtain ⟨e2, h3, -⟩ := node?_eq_some (node?_of_viewE hv)
  have h4 := hwf.apart e e1 h e2 h1 h3 hlt
  have h5 : 3 ≤ (Node.e w).units := by
    unfold Node.units
    split
    · exact Nat.le_refl 3
    · have : 3 ≤ (Node.e w).words := by
        cases w <;> simp only [Node.words] <;> (try split) <;> omega
      omega
  rw [h2] at h4
  exact Nat.le_trans (Nat.add_le_add_left h5 e) h4

/-- Every variable of the term is kept by the closing. -/
def Free (d : Nat) (vs : List Handle) (st : Store) (e : Handle) : Prop :=
  ∀ w, VarOf st w e → ∀ i T, st.viewE? w = some (.fvar i T) → (farNum i = true ∧ ¬ (d ≤ i ∧ i < d + vs.length)) ∨ (farNum i = false ∧ vs.idxOf? w = none)

/-- **The closing gives such a term back**, `c` binders passed. -/
theorem cl_none (d : Nat) (vs : List Handle) {st : Store} (hwf : st.WF2) : ∀ (h : Nat) (c : Nat), (st.decodeE h).isSome → Free d vs st h → 3 * c + h < 2 ^ 32 →
    clGoF2 d vs h c st = some (h, st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro c hd hf hc
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  have enter : ∀ (x : Nat) (c' : Nat), x ∈ (Node.e v).kids → (st.decodeE x).isSome → Free d vs st x → c' ≤ c + 1 → clEnterF2 d vs x c' st = some (x, st) := by
    intro x c' hx hdx hfx hc'
    have h3 := kid3 hwf hv hx hdx
    rw [clEnterF2]
    split
    · rfl
    · exact ih x (show x < h by omega) c' hdx hfx (by omega)
  have lt : ∀ x : Nat, x ∈ (Node.e v).kids → x < h := fun x hx => hwf.toWF.kids_lt (node?_of_viewE hv) x hx
  have hc1 : ∀ x : Nat, x ∈ (Node.e v).kids → (st.decodeE x).isSome → c + 1 < absLim := by
    intro x hx hdx
    have h3 := kid3 hwf hv hx hdx
    unfold absLim
    omega
  cases v with
  | fvar i T => exact CtxGo.cl_fvar_out hv (hf h (.here hv) i T hv)
  | bvar _ => exact CtxGo.cl_leaf hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])
  | sort _ => exact CtxGo.cl_leaf hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])
  | const _ _ => exact CtxGo.cl_leaf hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])
  | natLit _ => exact CtxGo.cl_leaf hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])
  | strLit _ => exact CtxGo.cl_leaf hv (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf]) (by simp [tagOf])
  | app f a =>
    obtain ⟨k1, k2⟩ := ConLecheX86.Prove.Walk.kids_app hwf.toWF hv
    have m1 : f ∈ (Node.e (.app f a)).kids := by simp [Node.kids]
    have m2 : a ∈ (Node.e (.app f a)).kids := by simp [Node.kids]
    exact CtxGo.cl_app_same hv (lt f m1) (lt a m2) (enter f c m1 k1 (fun w hw => hf w (.appF hv hw)) (Nat.le_succ c))
      (enter a c m2 k2 (fun w hw => hf w (.appA hv hw)) (Nat.le_succ c)) hwf.toWF (Ext.refl _)
  | lam t b =>
    obtain ⟨k1, k2⟩ := ConLecheX86.Prove.Walk.kids_lam hwf.toWF hv
    have m1 : t ∈ (Node.e (.lam t b)).kids := by simp [Node.kids]
    have m2 : b ∈ (Node.e (.lam t b)).kids := by simp [Node.kids]
    exact CtxGo.cl_lam_same hv (lt t m1) (lt b m2) (hc1 t m1 k1) (enter t c m1 k1 (fun w hw => hf w (.lamT hv hw)) (Nat.le_succ c))
      (enter b (c + 1) m2 k2 (fun w hw => hf w (.lamB hv hw)) (Nat.le_refl _)) hwf.toWF (Ext.refl _)
  | forallE t b =>
    obtain ⟨k1, k2⟩ := ConLecheX86.Prove.Walk.kids_forallE hwf.toWF hv
    have m1 : t ∈ (Node.e (.forallE t b)).kids := by simp [Node.kids]
    have m2 : b ∈ (Node.e (.forallE t b)).kids := by simp [Node.kids]
    exact CtxGo.cl_forallE_same hv (lt t m1) (lt b m2) (hc1 t m1 k1) (enter t c m1 k1 (fun w hw => hf w (.piT hv hw)) (Nat.le_succ c))
      (enter b (c + 1) m2 k2 (fun w hw => hf w (.piB hv hw)) (Nat.le_refl _)) hwf.toWF (Ext.refl _)
  | letE t x b =>
    obtain ⟨k1, k2, k3⟩ := ConLecheX86.Prove.Walk.kids_letE hwf.toWF hv
    have m1 : t ∈ (Node.e (.letE t x b)).kids := by simp [Node.kids]
    have m2 : x ∈ (Node.e (.letE t x b)).kids := by simp [Node.kids]
    have m3 : b ∈ (Node.e (.letE t x b)).kids := by simp [Node.kids]
    exact CtxGo.cl_letE_same hv (lt t m1) (lt x m2) (lt b m3) (hc1 t m1 k1) (enter t c m1 k1 (fun w hw => hf w (.letT hv hw)) (Nat.le_succ c))
      (enter x c m2 k2 (fun w hw => hf w (.letV hv hw)) (Nat.le_succ c)) (enter b (c + 1) m3 k3 (fun w hw => hf w (.letB hv hw)) (Nat.le_refl _)) hwf.toWF (Ext.refl _)
  | proj s i e =>
    have k1 := (ConLecheX86.Prove.Walk.kids_proj hwf.toWF hv).2
    have m1 : e ∈ (Node.e (.proj s i e)).kids := by simp [Node.kids]
    exact CtxGo.cl_proj_same hv (lt e m1) (enter e c m1 k1 (fun w hw => hf w (.proj hv hw)) (Nat.le_succ c)) hwf.toWF (Ext.refl _)

theorem _root_.ConLecheX86.F2.Prove.Ctx.VarOf.fvar {st : Store} {w e : Handle} (h : VarOf st w e) : ∃ i T, st.viewE? w = some (.fvar i T) := by
  induction h with
  | here hv => exact ⟨_, _, hv⟩
  | _ => assumption

/-- **A term whose variables stand below the nest holds none of it**: `q` the largest place, below the nest's first one. -/
theorem free_of_stands [X86WP.XHost] {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {h c q : Nat} (hn : Nest x S h c) (hd : x.d < 65536) (hq : q < x.d)
    (hs : Stands x.st x.opened h q) : Free x.d x.vs x.st h := by
  intro w hw i T hv
  have hbw := hn.bok.wf
  have hw0 := hw.old hbw hn.ext hn.dec
  obtain ⟨i', T', hv'⟩ := hw0.fvar
  have e := (hn.ext.viewE? hv').symm.trans hv
  simp only [Option.some.injEq, NodeE.fvar.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hwz : w ≠ 0 := fun h0 => by
    have := ConLecheX86.Link.viewE_pos hbw hv'
    rw [h0] at this
    exact Nat.lt_irrefl 0 this
  have hname : ∀ p : Nat, x.opened[p]? = some w → nameBase ≤ i' := by
    intro p hp
    obtain ⟨T2, hT2⟩ := hn.ctab.name p w hp hwz
    have e := hv'.symm.trans hT2
    simp only [Option.some.injEq, NodeE.fvar.injEq] at e
    rw [e.1]; exact Nat.le_add_right _ _
  have hfar : farNum i' = false := by
    rcases hs.at_ w hw with ⟨p, -, hp⟩ | ⟨j, T2, h1, h2⟩
    · have := hname p hp
      unfold farNum; unfold nameBase at this; exact decide_eq_false (by omega)
    · have e := hv.symm.trans h1
      simp only [Option.some.injEq, NodeE.fvar.injEq] at e
      unfold farNum; rw [e.1]; exact decide_eq_false (by omega)
  refine .inr ⟨hfar, ?_⟩
  rcases hn.places w i' T' hv' with ⟨⟨h1, h2, h3, h4⟩, -, -⟩ | ⟨-, h1⟩
  · exfalso
    obtain ⟨p, hp⟩ : ∃ p, (x.bi.us.getD (w + 5) 0#32).toNat = p := ⟨_, rfl⟩
    rw [hp] at h1 h2 h3 h4
    have h1' : p < 65536 := h1
    have ho := hn.opn (by omega) hd
    have hpl : p < x.opened.length := by
      have : min (x.d + x.vs.length) 65536 ≤ x.opened.length := ho
      omega
    have hg := List.getElem?_eq_getElem hpl
    have hwp : x.opened[p]? = some w := by
      rw [hg]
      exact congrArg some ((hn.ctab.node p _ hg).symm.trans h2)
    rcases hs.at_ w hw with ⟨r, hr, hr2⟩ | ⟨j, T2, h5, h6⟩
    · have := hn.cpl r w hr2 hwz
      omega
    · have e := hv.symm.trans h5
      simp only [Option.some.injEq, NodeE.fvar.injEq] at e
      have := hname p hwp
      unfold nameBase at this
      omega
  · exact h1.resolve_left (by rw [hfar]; decide)

/-- **`ctx_go__none`**: the walk gives the term back. An empty nest closes nothing; else the nest is open, and so is every place below it. -/
theorem go_none [X86WP.XHost] {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {h c q : Nat} (hwf : x.st.WF2) (hn : Nest x S h c) (hd : x.d < 65536) (hq : q < x.d)
    (hs : q < x.opened.length → Stands x.st x.opened h q) : clGoF2 x.d x.vs h c x.st = some (h, x.st) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hn.dec
  have hdec : (x.st.decodeE h).isSome := by rw [decodeE_ext hn.ext hE]; rfl
  refine cl_none x.d x.vs hwf h c hdec ?_ hn.deep
  rcases Nat.eq_zero_or_pos x.vs.length with h0 | h0
  · intro w _ i T _
    cases hf : farNum i with
    | true => exact .inl ⟨rfl, by omega⟩
    | false => exact .inr ⟨rfl, by rw [List.length_eq_zero_iff.mp h0]; rfl⟩
  · have ho : min (x.d + x.vs.length) 65536 ≤ x.opened.length := hn.opn h0 hd
    exact free_of_stands hn hd hq (hs (by omega))

end ConLecheX86.F2.Prove.Walk
