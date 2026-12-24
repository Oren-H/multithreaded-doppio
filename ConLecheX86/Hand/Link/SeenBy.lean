module
public import ConLecheX86.Hand.Link.ProjLazy
public import ConLecheX86.Hand.Model.SeenBy

@[expose] public section

namespace ConLecheX86.Hand.Link.SeenBy

open ConLeche ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Link Std.WP
open ConLecheX86.Hand.Model.SeenBy

variable {P env : Env} {fe : EnvV}

theorem getU_xPut_mark (s : RState) (v : Nat) (pe : Handle) (e : Bool) (sl : Slot) (key : Handle) :
    (s.xPut pe fun x => { x with seen := v }).getU e sl key = s.getU e sl key := by
  have hb : ∀ p : XRec → Option Handle, (∀ x, p { x with seen := v } = p x) → p { seen := v } = none →
      ((s.xPut pe fun x => { x with seen := v }).xrec[key]?).bind p = (s.xrec[key]?).bind p := by
    intro p hp h0
    unfold RState.xPut
    split
    · rename_i x hx
      simp only [Std.HashMap.getElem?_insert]
      split
      · rename_i hk
        rw [← eq_of_beq hk, hx]
        simpa using hp x
      · rfl
    · rename_i hx
      split
      · simp only [Std.HashMap.getElem?_insert]
        split
        · rename_i hk
          rw [← eq_of_beq hk, hx]
          simpa using h0
        · rfl
      · rfl
  cases e <;> cases sl <;> simp only [RState.getU, RState.xPut_t1, RState.xPut_t2] <;>
    first | exact hb _ (fun _ => rfl) rfl | exact ConLecheX86.Link.RState.xGet_eq s pe key (fun _ => rfl) rfl

/-- `getU_xPut_mark` as an equation of the slot's read functions (the form `RState.memos` holds them in). -/
theorem getU_xPut_mark_fun (s : RState) (v : Nat) (pe : Handle) (e : Bool) (sl : Slot) :
    (s.xPut pe fun x => { x with seen := v }).getU e sl = s.getU e sl :=
  funext (getU_xPut_mark s v pe e sl)

/-- The mark's write keeps the binary memo's reads (`getB` reads the PAIR only). -/
theorem getB_xPut_mark (s : RState) (v : Nat) (pe : Handle) (e : Bool) :
    (s.xPut pe fun x => { x with seen := v }).getB e = s.getB e := by
  rw [RState.xPut_eq]
  rfl

/-- The mark's write keeps both memo sets. -/
theorem memos_xPut_mark (s : RState) (v : Nat) (pe : Handle) (e : Bool) :
    (s.xPut pe fun x => { x with seen := v }).memos e = s.memos e := by
  have hW : (s.xPut pe fun x => { x with seen := v }).getW = s.getW := RState.getW_xPut s pe fun _ => rfl
  have hP : (s.xPut pe fun x => { x with seen := v }).wayAt = s.wayAt := by rw [RState.xPut_eq]; rfl
  have h2 : (s.xPut pe fun x => { x with seen := v }).pair2 = s.pair2 := by rw [RState.xPut_eq]
  simp only [RState.memos, getU_xPut_mark_fun, getB_xPut_mark, hW, hP, h2]

end ConLecheX86.Hand.Link.SeenBy
