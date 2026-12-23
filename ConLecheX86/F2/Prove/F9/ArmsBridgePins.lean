import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW sat_pure_ofW)
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW keptLitRestW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt quotCode)
open ConLecheX86.Model.Layout (W_END W_ARENA C_STACK_SLACK)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgePins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole

/-! ## 1. The consequence rule with the callee's answer in hand -/

section Refine
open Kraken.Stack (Owned Reserve)
open Std Std.ExtHashMap
variable {α β : Type}

/-- **`Contract.Meets.refine` with `res` handed to the post**: the post
entailment may use what the callee's `res` says of the return registers. -/
theorem meets_refine_res [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end Refine

theorem bp_ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl P

/-! ## 2. The environment view's invariant `EnvOKV` from `EnvRep` (no overlay) -/

theorem bp_find?_none_rev {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ (i : Nat) (c : α), l.reverse[i]? = some c → p c = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro c hc
  have hc' : c ∈ l.reverse := List.mem_reverse.mpr hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc'
  have := h i c (by rw [List.getElem?_eq_getElem hi, hci])
  simp [this]

theorem bp_find?_some_rev {α : Type} : ∀ (l : List α) (p : α → Bool) (i : Nat) (c : α),
    l.reverse[i]? = some c → p c = true →
    (∀ i' (c' : α), i < i' → l.reverse[i']? = some c' → p c' = false) → l.find? p = some c
  | [], _, i, c, hc, _, _ => by simp at hc
  | a :: t, p, i, c, hc, hp, hgt => by
    have hrev : (a :: t).reverse = t.reverse ++ [a] := List.reverse_cons
    have hlt : i < t.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      simpa using this
    by_cases hit : i = t.length
    · subst hit
      have hca : c = a := by
        rw [hrev, List.getElem?_append_right (by simp)] at hc
        simpa using hc.symm
      subst hca
      simp [hp]
    · have hit' : i < t.length := by omega
      have hpa : p a = false := hgt t.length a (by omega)
        (by rw [hrev, List.getElem?_append_right (by simp)]; simp)
      rw [List.find?_cons, hpa]
      refine bp_find?_some_rev t p i c ?_ hp ?_
      · rw [hrev, List.getElem?_append_left (by simpa using hit')] at hc; exact hc
      · intro i' c' hii' hc'
        have hi'lt : i' < t.length := (List.getElem?_eq_some_iff.mp hc').1 |> fun h => by simpa using h
        exact hgt i' c' hii' (by rw [hrev, List.getElem?_append_left (by simpa using hi'lt)]; exact hc')

/-- A successful `mapM` in `Option`, read at a position of the result. -/
theorem bp_mapM_pos {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r)
    {i : Nat} {b : β} (hb : r[i]? = some b) : ∃ a, l[i]? = some a ∧ f a = some b := by
  have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? h i
  rw [hb] at hg
  cases ha : l[i]? with
  | none => rw [ha] at hg; simp at hg
  | some a => rw [ha] at hg; exact ⟨a, rfl, hg⟩

/-- A successful `mapM` in `Option`, read at a position of the input. -/
theorem bp_mapM_pos' {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r)
    {i : Nat} {a : α} (ha : l[i]? = some a) : ∃ b, f a = some b ∧ r[i]? = some b := by
  have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? h i
  rw [ha] at hg
  have hlt : i < r.length := by
    rw [ConLecheX86.Prove.F9.Pin.mapM_some_length h]; exact (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨r[i], ?_, List.getElem?_eq_getElem hlt⟩
  rw [← List.getElem?_eq_getElem hlt]; exact hg

theorem bp_lt_of_decl {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {h : Handle} {k : Nat} (hk : st.declOf h = k + 1) : ∃ c, V.base.consts[k]? = some c ∧ c.cv.name = h := by
  obtain ⟨v, hv⟩ := hr.decl_name h (by omega)
  have ho := (hr.word h v hv).2 k hk
  have hlt : k < e.off.length := by
    rcases hx : e.off[k]? with _ | o
    · rw [hx] at ho; cases ho
    · exact (List.getElem?_eq_some_iff.mp hx).1
  rw [hr.off_len] at hlt
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨V.base.consts[k], Array.getElem?_eq_getElem hlt⟩
  exact ⟨c, hc, hr.name h v k c hv hk hc⟩

theorem bp_findH_zero {st : Store} {E : EnvT} {n : Handle} (hd : st.declOf n = 0) : E.findH st n = none := by
  delta EnvT.findH; rw [hd]

theorem bp_findH_succ {st : Store} {E : EnvT} {n : Handle} {k : Nat} (hd : st.declOf n = k + 1) :
    E.findH st n = E.consts[k]? := by
  delta EnvT.findH; rw [hd]

theorem envOKV_ofT {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {env : Env}
    (hwf : st.WF) (hr : EnvRep st (EnvV.ofT E wk) img e) (hd : E.decode st = some env) (hwk : WkOK st wk) :
    EnvOKV st (EnvV.ofT E wk) env := by
  have hd' : (E.consts.toList.mapM st.decCI).bind (fun cs => (E.tables.toList.mapM st.decPT).bind
      (fun ts => some (⟨cs.reverse, ts.reverse⟩ : Env))) = some env := hd
  obtain ⟨cs, hcs, hcons⟩ : ∃ cs, E.consts.toList.mapM st.decCI = some cs ∧ env.consts = cs.reverse := by
    rcases h1 : E.consts.toList.mapM st.decCI with _ | cs
    · rw [h1] at hd'; simp at hd'
    · rcases h2 : E.tables.toList.mapM st.decPT with _ | ts
      · rw [h1, h2] at hd'; simp at hd'
      · rw [h1, h2] at hd'
        have he : (⟨cs.reverse, ts.reverse⟩ : Env) = env := Option.some.inj hd'
        exact ⟨cs, rfl, by rw [← he]⟩
  refine ⟨?_, ?_, hwk⟩
  · have e1 : (EnvV.ofT E wk).decode st = (E.decode st).bind (fun env => some env) := by
      first
        | rfl
        | (simp only [EnvV.decode, EnvV.ofT, List.mapM_nil]; rfl)
    rw [e1, hd]
    try rfl
  · intro n N hN
    have hfv : (EnvV.ofT E wk).findV st n = E.findH st n := by
      first
        | rfl
        | simp only [EnvV.findV, EnvV.ofT, List.find?_nil]
    have hfind : env.find? N = env.consts.find? (fun c => c.name == N) := rfl
    rw [hfv, hfind, hcons]
    rcases hk : st.declOf n with _ | k
    · rw [bp_findH_zero hk]
      symm
      apply bp_find?_none_rev
      intro i c hc
      rw [List.reverse_reverse] at hc
      obtain ⟨c0, hc0, hdc⟩ := bp_mapM_pos hcs hc
      show (c.name == N) = false
      cases hb : (c.name == N) with
      | false => rfl
      | true =>
        exfalso
        have h1 : st.decodeN c0.cv.name = some N := by
          rw [ConLecheX86.Link.decCI_name hdc, beq_iff_eq.mp hb]
        have h2 : c0.cv.name = n := ConLecheX86.Link.decodeN_inj hwf h1 hN
        have h3 := hr.own_decl i c0 (by rw [← Array.getElem?_toList]; exact hc0)
        rw [h2, hk] at h3
        omega
    · obtain ⟨c, hc, hcn⟩ := bp_lt_of_decl hr hk
      have hc' : E.consts[k]? = some c := hc
      rw [bp_findH_succ hk, hc']
      obtain ⟨ci, hdc, hci⟩ := bp_mapM_pos' hcs (by rw [Array.getElem?_toList]; exact hc')
      show st.decCI c = _
      rw [hdc]
      symm
      apply bp_find?_some_rev cs.reverse _ k ci (by rw [List.reverse_reverse]; exact hci)
      · show (ci.name == N) = true
        have h1 := ConLecheX86.Link.decCI_name hdc
        rw [hcn, hN] at h1
        have h2 : ci.name = N := (Option.some.inj h1).symm
        simp [h2]
      · intro i' c' hlt hc''
        rw [List.reverse_reverse] at hc''
        obtain ⟨c0, hc0, hdc0⟩ := bp_mapM_pos hcs hc''
        show (c'.name == N) = false
        cases hb : (c'.name == N) with
        | false => rfl
        | true =>
          exfalso
          have h1 : st.decodeN c0.cv.name = some N := by
            rw [ConLecheX86.Link.decCI_name hdc0, beq_iff_eq.mp hb]
          have h2 : c0.cv.name = n := ConLecheX86.Link.decodeN_inj hwf h1 hN
          have h3 := hr.own_decl i' c0 (by rw [← Array.getElem?_toList]; exact hc0)
          rw [h2, hk] at h3
          omega

/-! ## 3. The view's cells in the checks' order -/

section View
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

def ghostP (S B : BitVec 64) (σ : St L2) (g : DG O) (lo : BitVec 64) (env : Env) : PinsB.PArgs :=
  ⟨S, B, σ.rs.store, g.w.img, fvW σ, env, g.w.env, g.w.hs, g.phi, g.lim, lo⟩

def PC (S B : BitVec 64) (g : DG O) (f : Nat) : SepProp :=
  StoreCells2 B S g.w.img ∗ EnvCells S g.w.env ∗ ConLecheX86.Prove.Env.FuelCell S f ∗ ((S + 56#64) ↦₆₄ g.lim) ∗
    X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs

/-! ## 5. The record value's facts (the value checks' `CvA.ok`) -/

omit [XHost] in
/-- BLOCK's words are the list's cells and the rest of DECL / BLOCK. -/
theorem declCells_block (S : BitVec 64) (d : DeclImg) (k : Nat) :
    DeclCells S d = (PinsB.LList.cells ⟨d.bb, d.bw, k⟩ ∗
      (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
        ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
        ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
        (d.db ↦₆₄* d.dw))) := by
  show (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw) ∗ (d.bb ↦₆₄* d.bw)) = ((d.bb ↦₆₄* d.bw) ∗ _)
  ac_rfl

/-- The list's access fact from DECL / BLOCK's. -/
theorem lacc_of (S : BitVec 64) (d : DeclImg) (k : Nat) (h : DeclAcc S d) : PinsB.LList.acc ⟨d.bb, d.bw, k⟩ :=
  RdOK.of_wr h.2.2

omit [XHost] in
theorem quotCode_slot (q : QuotKind) : quotCode q = q.slot := by
  cases q <;> rfl

/-! ## 6. The four bridges, under the named facts -/

end View

end ConLecheX86.F2.Prove.F9.Arms.BridgePins
