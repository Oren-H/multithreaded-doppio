import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Rfv.FvAtM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.F2.Prove.F11.Replace.RfvAux
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

/-- A success leaves the store as it is or raises its top. -/
def Gr {α : Type} (run : Store → Option (α × Store)) : Prop :=
  ∀ s r s1, run s = some (r, s1) → s1 = s ∨ s.top < s1.top

/-- A success that leaves a well-formed store as it is does the same from every larger well-formed store. -/
def Un {α : Type} (run : Store → Option (α × Store)) : Prop :=
  ∀ s r, s.WF2 → run s = some (r, s) → ∀ s2, Ext s s2 → s2.WF2 → run s2 = some (r, s2)

/-- Both. -/
def GU {α : Type} (run : Store → Option (α × Store)) : Prop := Gr run ∧ Un run

theorem GU.congr {α : Type} {run run' : Store → Option (α × Store)} (h : GU run) (he : ∀ s, run' s = run s) :
    GU run' := by
  have e : run' = run := funext he
  rw [e]; exact h

theorem GU.pure {α : Type} (a : α) : GU (fun s => some (a, s)) := by
  refine ⟨fun s r s1 h => ?_, fun s r _ h s2 _ _ => ?_⟩
  · cases h; exact Or.inl rfl
  · cases h; rfl

theorem GU.none {α : Type} : GU (fun _ => (Option.none : Option (α × Store))) :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem GU.bind {α β : Type} {run1 : Store → Option (α × Store)} {run2 : α × Store → Option (β × Store)}
    (h1 : GU run1) (h2 : ∀ a, GU (fun s => run2 (a, s))) : GU (fun s => (run1 s).bind run2) := by
  refine ⟨fun s r s1 h => ?_, fun s r hwf h s2 hx hw => ?_⟩
  · obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp h
    rcases h1.1 s a sa e1 with rfl | l1 <;> rcases (h2 a).1 sa r s1 e2 with rfl | l2
    · exact Or.inl rfl
    · exact Or.inr l2
    · exact Or.inr l1
    · exact Or.inr (Nat.lt_trans l1 l2)
  · obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp h
    have hsa : sa = s := by
      rcases h1.1 s a sa e1 with e | l1
      · exact e
      · rcases (h2 a).1 sa r s e2 with e | l2
        · exact e.symm
        · exact absurd (Nat.lt_trans l1 l2) (Nat.lt_irrefl _)
    subst hsa
    show (run1 s2).bind run2 = _
    rw [h1.2 sa a hwf e1 s2 hx hw, Option.bind_some]
    exact (h2 a).2 sa r hwf e2 s2 hx hw

theorem GU.map {α β : Type} {run : Store → Option (α × Store)} (g : α → β) (h : GU run) :
    GU (fun s => (run s).map (fun p => (g p.1, p.2))) := by
  refine ⟨fun s r s1 hr => ?_, fun s r hwf hr s2 hx hw => ?_⟩
  · obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.map_eq_some_iff.mp hr
    cases e2
    exact h.1 s a sa e1
  · obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.map_eq_some_iff.mp hr
    cases e2
    show (run s2).map _ = _
    rw [h.2 _ a hwf e1 s2 hx hw]; rfl

theorem GU.intern (v : Node) : GU (fun s => s.intern2 v) := by
  refine ⟨fun s r s1 h => ?_, fun s r hwf h s2 hx hw => ?_⟩
  · simp only [] at h
    unfold Store.intern2 at h
    split at h
    · cases h; exact Or.inl rfl
    · split at h
      · cases h
        exact Or.inr (by have := Node.units_pos v; have := top_le_place s.top v; simp only; omega)
      · cases h
  · simp only [] at h
    unfold Store.intern2 at h
    split at h
    · rename_i hr hidx
      cases h
      exact ConLecheX86.F2.Prove.F11.Replace.RfvAux.intern_found hw hx ((hwf.index v r).mp hidx)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        have e := congrArg Store.top h.2
        have := Node.units_pos v
        have := top_le_place s.top v
        simp only at e
        omega
      · cases h

theorem GU.internE (v : NodeE) : GU (fun s => s.internE2 v) := GU.intern (.e v)
theorem GU.internL (v : NodeL) : GU (fun s => s.internL2 v) := GU.intern (.l v)

/-- The maker of a variable: an intern below `2 ^ 29`, no answer from there on. -/
theorem GU.mkFVar (i : Nat) (ty : Handle) : GU (fun s => s.mkFVar2 i ty) := by
  by_cases hi : i < 2 ^ 29
  · exact GU.congr (GU.internE (.fvar i ty)) (fun _ => ConLecheX86.Link.mkFVar2_eq hi)
  · exact GU.congr GU.none (fun _ => by unfold Store.mkFVar2; rw [ite_eq_right hi])

theorem GU.appNW : ∀ (as : List Handle) (hd : Handle), GU (fun s => mkAppNWF2 s hd as)
  | [], hd => GU.congr (GU.pure hd) (fun _ => rfl)
  | a :: as, hd => by
    rw [show (fun s => mkAppNWF2 s hd (a :: as)) = _ from funext fun _ => mkAppNW_cons_b]
    refine GU.bind (GU.internE (.app hd a)) fun fa => ?_
    exact GU.appNW as fa

/-! ## The walk, at a map whose variable lookups have both facts -/

section Walk

variable {f : FvMap}

theorem rfv_app_g {h a b : Handle} {s : Store} (hv : s.viewE? h = some (.app a b)) (hg : ¬(a < h ∧ b < h)) :
    rfv f h s = none := by
  rw [rfv.eq_def f h s, hv]
  by_cases ha : a < h
  · have hb : ¬ b < h := fun hb => hg ⟨ha, hb⟩
    simp only [ha, hb, ↓reduceIte]
  · simp only [ha, ↓reduceIte]

theorem rfv_lam_g {h a b : Handle} {s : Store} (hv : s.viewE? h = some (.lam a b)) (hg : ¬(a < h ∧ b < h)) :
    rfv f h s = none := by
  rw [rfv.eq_def f h s, hv]
  by_cases ha : a < h
  · have hb : ¬ b < h := fun hb => hg ⟨ha, hb⟩
    simp only [ha, hb, ↓reduceIte]
  · simp only [ha, ↓reduceIte]

theorem rfv_pi_g {h a b : Handle} {s : Store} (hv : s.viewE? h = some (.forallE a b))
    (hg : ¬(a < h ∧ b < h)) : rfv f h s = none := by
  rw [rfv.eq_def f h s, hv]
  by_cases ha : a < h
  · have hb : ¬ b < h := fun hb => hg ⟨ha, hb⟩
    simp only [ha, hb, ↓reduceIte]
  · simp only [ha, ↓reduceIte]

theorem rfv_let_g {h a b c : Handle} {s : Store} (hv : s.viewE? h = some (.letE a b c))
    (hg : ¬(a < h ∧ b < h ∧ c < h)) : rfv f h s = none := by
  rw [rfv.eq_def f h s, hv]
  by_cases ha : a < h
  · by_cases hb : b < h
    · have hc : ¬ c < h := fun hc => hg ⟨ha, hb, hc⟩
      simp only [ha, hb, hc, ↓reduceIte]
    · simp only [ha, hb, ↓reduceIte]
  · simp only [ha, ↓reduceIte]

theorem rfv_proj_g {h sn x : Handle} {i : Nat} {s : Store} (hv : s.viewE? h = some (.proj sn i x))
    (hg : ¬ x < h) : rfv f h s = none := by
  rw [rfv.eq_def f h s, hv]
  simp only [hg, ↓reduceIte]

/-- The walk's run at `h` in bind form at every store where `h` is viewed as `v` (or none for a failed guard). -/
noncomputable def walkRun (f : FvMap) (h : Handle) : NodeE → Store → Option (Handle × Store)
  | .fvar i _ => fun s => if i < 2 ^ 29 then (fvAt f i s).map (fun p => (p.1.getD h, p.2)) else none
  | .app a b => fun s => if a < h ∧ b < h then
      (rfv f a s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkApp2 p.1 q.1)) else none
  | .lam t b => fun s => if t < h ∧ b < h then
      (rfv f t s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkLam2 p.1 q.1)) else none
  | .forallE t b => fun s => if t < h ∧ b < h then
      (rfv f t s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkForallE2 p.1 q.1)) else none
  | .letE t v b => fun s => if t < h ∧ v < h ∧ b < h then
      (rfv f t s).bind (fun p => (rfv f v p.2).bind (fun q => (rfv f b q.2).bind
        (fun w => w.2.mkLetE2 p.1 q.1 w.1))) else none
  | .proj sn i x => fun s => if x < h then (rfv f x s).bind (fun p => p.2.mkProj2 sn i p.1) else none
  | _ => fun s => some (h, s)

theorem rfv_walkRun {h : Handle} {v : NodeE} {s : Store} (hv : s.viewE? h = some v) :
    rfv f h s = walkRun f h v s := by
  cases v with
  | fvar i ty =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_fvar_b hv g
    · rename_i g; exact rfv_name hv g
  | app a b =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_app_b hv g.1 g.2
    · rename_i g; exact rfv_app_g hv g
  | lam t b =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_lam_b hv g.1 g.2
    · rename_i g; exact rfv_lam_g hv g
  | forallE t b =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_pi_b hv g.1 g.2
    · rename_i g; exact rfv_pi_g hv g
  | letE t x b =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_let_b hv g.1 g.2.1 g.2.2
    · rename_i g; exact rfv_let_g hv g
  | proj sn i x =>
    simp only [walkRun]
    split
    · rename_i g; exact rfv_proj_b hv g
    · rename_i g; exact rfv_proj_g hv g
  | bvar i => exact rfv_bvar hv
  | sort u => exact rfv_sort hv
  | const n us => exact rfv_const hv
  | natLit k => exact rfv_natLit hv
  | strLit x => exact rfv_strLit hv

theorem walkRun_gu (hfv : ∀ i, GU (fvAt f i)) {h : Handle} (ih : ∀ a, a < h → GU (rfv f a)) :
    ∀ v, GU (walkRun f h v) := by
  intro v
  cases v with
  | fvar i ty =>
    by_cases g : i < 2 ^ 29
    · simp only [walkRun, g, ↓reduceIte]
      exact GU.map (fun o => o.getD h) (hfv i)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | app a b =>
    by_cases g : a < h ∧ b < h
    · simp only [walkRun, g, and_self, ↓reduceIte]
      refine GU.bind (ih a g.1) fun a2 => ?_
      dsimp only
      refine GU.bind (ih b g.2) fun b2 => ?_
      exact GU.internE (.app a2 b2)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | lam t b =>
    by_cases g : t < h ∧ b < h
    · simp only [walkRun, g, and_self, ↓reduceIte]
      refine GU.bind (ih t g.1) fun a2 => ?_
      dsimp only
      refine GU.bind (ih b g.2) fun b2 => ?_
      exact GU.internE (.lam a2 b2)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | forallE t b =>
    by_cases g : t < h ∧ b < h
    · simp only [walkRun, g, and_self, ↓reduceIte]
      refine GU.bind (ih t g.1) fun a2 => ?_
      dsimp only
      refine GU.bind (ih b g.2) fun b2 => ?_
      exact GU.internE (.forallE a2 b2)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | letE t x b =>
    by_cases g : t < h ∧ x < h ∧ b < h
    · simp only [walkRun, g, and_self, ↓reduceIte]
      refine GU.bind (ih t g.1) fun a2 => ?_
      dsimp only
      refine GU.bind (ih x g.2.1) fun b2 => ?_
      dsimp only
      refine GU.bind (ih b g.2.2) fun c2 => ?_
      exact GU.internE (.letE a2 b2 c2)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | proj sn i x =>
    by_cases g : x < h
    · simp only [walkRun, g, ↓reduceIte]
      refine GU.bind (ih x g) fun a2 => ?_
      exact GU.internE (.proj sn i a2)
    · simp only [walkRun, g, ↓reduceIte]; exact GU.none
  | bvar i => exact GU.pure h
  | sort u => exact GU.pure h
  | const n us => exact GU.pure h
  | natLit k => exact GU.pure h
  | strLit x => exact GU.pure h

/-- **Both facts for the walk** at a map whose lookups have them. -/
theorem rfv_gu_of (hfv : ∀ i, GU (fvAt f i)) : ∀ h, GU (rfv f h) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have hw := walkRun_gu hfv ih
  refine ⟨fun s r s1 hr => ?_, fun s r hwf hr s2 hx hw2 => ?_⟩
  · cases hv : s.viewE? h with
    | none => rw [rfv_none hv] at hr; cases hr
    | some v => rw [rfv_walkRun hv] at hr; exact (hw v).1 s r s1 hr
  · cases hv : s.viewE? h with
    | none => rw [rfv_none hv] at hr; cases hr
    | some v =>
      rw [rfv_walkRun hv] at hr
      rw [rfv_walkRun (hx.viewE? hv)]
      exact (hw v).2 s r hwf hr s2 hx hw2

theorem rfvList_gu_of (hr : ∀ h, GU (rfv f h)) : ∀ xs, GU (rfvList f xs)
  | [] => GU.congr (GU.pure []) (fun _ => rfvList_nil)
  | x :: xs => by
    rw [show rfvList f (x :: xs) = _ from funext fun _ => rfvList_cons_b]
    exact GU.bind (hr x) fun y => GU.map (fun ys => y :: ys) (rfvList_gu_of hr xs)

end Walk

/-! ## The lookups, every map -/

theorem holeS_gu (ctx : NestCtx) (prog : List NestHole) : ∀ n i, GU (holeS ctx prog n i) := by
  intro n
  induction n with
  | zero =>
    intro i
    by_cases c : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · rw [show holeS ctx prog 0 i = _ from funext fun _ => holeS_zero_pos c]
      refine GU.bind (GU.internE _) fun hd => ?_
      exact GU.map some (GU.appNW ctx.params hd)
    · exact GU.congr (GU.pure none) (fun _ => holeS_zero_neg c)
  | succ n ih =>
    intro i
    by_cases c : i = ctx.hiAt n
    · have hfv : ∀ j, GU (fvAt (.holeImg ctx prog n) j) := fun j => GU.congr (ih j) (fun _ => fvAt_hole)
      rw [show holeS ctx prog (n + 1) i = _ from funext fun _ => holeS_succ_pos c]
      refine GU.bind (rfvList_gu_of (rfv_gu_of hfv) _) fun ds => ?_
      dsimp only
      refine GU.bind (GU.internE _) fun hd => ?_
      exact GU.map some (GU.appNW ds hd)
    · exact GU.congr (ih i) (fun _ => holeS_succ_neg c)

theorem fvAt_gu : ∀ (f : FvMap) (i : Nat), GU (fvAt f i)
  | .holeImg ctx prog n, i => GU.congr (holeS_gu ctx prog n i) (fun _ => fvAt_hole)
  | .keyMap ds holes, i => GU.congr (GU.pure _) (fun _ => fvAt_key)
  | .erase, i => by
    rw [show fvAt .erase i = _ from funext fun _ => fvAt_erase_b]
    refine GU.bind (GU.internL .zero) fun z => ?_
    dsimp only
    refine GU.bind (GU.internE (.sort z)) fun so => ?_
    exact GU.map some (GU.mkFVar i so)
  | .canon pfvs, i => GU.congr (GU.pure _) (fun _ => fvAt_canon)

theorem rfv_gu (f : FvMap) (h : Handle) : GU (rfv f h) := rfv_gu_of (fvAt_gu f) h

/-! ## The results -/

/-- **A stable visit stays stable** as the store grows, for every map (no `FvMapOK`). -/
theorem stable_mono {f : FvMap} {h r : Handle} {st st' : Store} (hs : ConLecheX86.F2.Prove.F11.Replace.Stable f st h r) (hwf : st.WF2)
    (hx : Ext st st') (hw : st'.WF2) : ConLecheX86.F2.Prove.F11.Replace.Stable f st' h r :=
  (rfv_gu f h).2 st r hwf hs st' hx hw

/-- **`RfvP` survives a growth of the store**, at every level. -/
theorem rfvP_mono {F : FvMap} {st st' : Store} (hwf : st.WF2) (hx : Ext st st') (hw : st'.WF2)
    {key : BitVec 64} {res : BitVec 32} (h : RfvP F st key res) : RfvP F st' key res :=
  fun h' n a b c => stable_mono (h h' n a b c) hwf hx hw

end ConLecheX86.F2.Prove.F11.Rfv.FvAtM
