import ConLecheX86.F2.Models.Head.Num
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.Prove.F7.IotaB

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE FireLive NFlagW flagNumW)
open ConLecheX86.Prove.F7.IotaB (IsName)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-! ## The number of a name -/

theorem op_of (k : Nat) (h : k < 14) : ∃ op : NatBinOp, op.ctorIdx = k := by
  have : ∀ k : Fin 14, ∃ op : NatBinOp, op.ctorIdx = k.1 := by
    intro k
    match k with
    | 0 => exact ⟨.add, rfl⟩ | 1 => exact ⟨.sub, rfl⟩ | 2 => exact ⟨.mul, rfl⟩ | 3 => exact ⟨.pow, rfl⟩ | 4 => exact ⟨.beq, rfl⟩ | 5 => exact ⟨.ble, rfl⟩
    | 6 => exact ⟨.div, rfl⟩ | 7 => exact ⟨.mod, rfl⟩ | 8 => exact ⟨.gcd, rfl⟩ | 9 => exact ⟨.land, rfl⟩ | 10 => exact ⟨.lor, rfl⟩ | 11 => exact ⟨.xor, rfl⟩
    | 12 => exact ⟨.shiftLeft, rfl⟩ | 13 => exact ⟨.shiftRight, rfl⟩
  exact this ⟨k, h⟩

/-- The class of a flag number that the view's two facts allow is the name's number. -/
theorem cls_eq {fe : EnvV} {c : Handle} {w : BitVec 64} (hf : NFlagW fe.wk c w)
    (hx : ∀ op : NatBinOp, natBinOpOfH? fe c = some op ↔ flagNumW w = op.ctorIdx + 9) : numCls (flagNumW w) = numH fe c := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := hf
  generalize flagNumW w = b at h1 h3 h4 h5 h6 hx
  unfold numH
  cases he : natBinOpOfH? fe c with
  | some op =>
    have h := (hx op).1 he
    have := op_lt op
    dsimp only
    rw [numCls_mid (by omega) (by omega), h]
  | none =>
    have hno : ¬ (9 ≤ b ∧ b ≤ 22) := by
      rintro ⟨ha, hb⟩
      obtain ⟨op, ho⟩ := op_of (b - 9) (by omega)
      have := (hx op).2 (by omega)
      rw [he] at this; cases this
    dsimp only
    by_cases c5 : b = 23
    · rw [ite_eq_left (h5.2 c5), c5]; rfl
    rw [ite_eq_right (fun h => c5 (h5.1 h))]
    by_cases c6 : b = 24
    · rw [ite_eq_left (h6.2 c6), c6]; rfl
    rw [ite_eq_right (fun h => c6 (h6.1 h))]
    by_cases c1 : 8 ≤ b ∧ b < 15
    · rw [ite_eq_left (h1.2 c1), show b = 8 by omega]; rfl
    rw [ite_eq_right (fun h => c1 (h1.1 h))]
    by_cases c3 : 25 ≤ b
    · have : (byteOpNamesH fe.wk c || ofListGateNamesH fe.wk c) = true := by
        rw [Bool.or_eq_true]
        by_cases c4 : 26 ≤ b
        · exact Or.inr (h4.2 c4)
        · exact Or.inl (h3.2 (by omega))
      rw [ite_eq_left this]; unfold numCls
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · have : ¬ (byteOpNamesH fe.wk c || ofListGateNamesH fe.wk c) = true := by
        rw [Bool.or_eq_true]
        rintro (h | h)
        · have := h3.1 h; omega
        · have := h4.1 h; omega
      rw [ite_eq_right this]; unfold numCls
      rw [ite_eq_left (by omega)]

variable [XHost] in
/-- **The number of a name**: byte 20 of a name's node, its five low bits, is of the class of the name's number. -/
theorem num_ok (W : KView) {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {c : Handle} {v : NodeN} (hr : KRep (KView.withEnv W) fe x σ)
    (hn : σ.store.node? c = some (.n v)) : numCls ((x.img.us.getD (c + 5) 0#32).toNat % 32) = numH fe c := by
  have hE : EnvOKW fe σ.store x.img x.env := hr.2.2.1
  have e : flagNumW (u64At x.img.us (c + 4)) = (x.img.us.getD (c + 5) 0#32).toNat % 32 := by
    have hu := toNat_u64AtU x.img.us (c + 4)
    have h0 := (x.img.us.getD (c + 4) 0#32).isLt
    have hu' : (u64At x.img.us (c + 4)).toNat = (x.img.us.getD (c + 4) 0#32).toNat + (x.img.us.getD (c + 5) 0#32).toNat * 2 ^ 32 := hu
    unfold flagNumW
    omega
  rw [← e]
  refine cls_eq (hE.flags c v hn) fun op => ?_
  have h := hE.flagsX c v hn op
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  exact h

/-! ## A recursor's record -/

/-- What the table's link finds, the view finds: no overlay constant has the name of one of the table's (`EnvRep.fresh`). -/
theorem findV_of_base {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : F2.Prove.Env.EnvRep st V img e) {n : Handle}
    {c : CInfoH} (hf : V.base.findH st n = some c) : V.findV st n = some c := by
  unfold EnvV.findV
  cases ho : V.ovl.find? (fun c => c.cv.name == n) with
  | none => exact hf
  | some c' =>
    exfalso
    have hm : c' ∈ V.ovl := List.mem_of_find?_eq_some ho
    have hname : c'.cv.name = n := by simpa using List.find?_some ho
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
    have hrec := hr.ovl j c' (by rw [List.getElem?_eq_getElem hj, hjc])
    have hn : j < e.n := by rw [← hr.ovl_len]; simpa using hj
    obtain ⟨-, hnw, v, hv⟩ := hr.fresh j hn
    have hen : ConLecheX86.Prove.Env.entName e j = n := hrec.2.1.trans hname
    rw [hen] at hnw hv
    have hd := ((hr.word n v hv).1).mpr hnw
    unfold EnvT.findH at hf
    rw [hd] at hf; cases hf

theorem base_name {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : F2.Prove.Env.EnvRep st V img e) {n : Handle}
    {c : CInfoH} (hf : V.base.findH st n = some c) : c.cv.name = n := by
  unfold EnvT.findH at hf
  split at hf
  · rename_i k hd
    obtain ⟨v, hv⟩ := hr.decl_name n (by omega)
    exact hr.name n v k c hv hd hf
  · cases hf

variable [XHost] in
/-- **A recursor's record found by the table's link**, at every view with the environment part. -/
theorem rec_live (W : KView) {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {n : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (hr : KRep (KView.withEnv W) fe x σ) (hf : fe.base.findH σ.store n = some (.recInfo cv mI rP isK rules)) :
    n = cv.name ∧ (σ.store.decodeE cv.type).isSome ∧ (∀ rl ∈ rules, IsName σ.store rl.ctor) ∧ IsName σ.store cv.name ∧
      ∀ rl ∈ rules, FireLive σ.store rl.fire := by
  have hE : EnvOKW fe σ.store x.img x.env := hr.2.2.1
  have hV := findV_of_base hE.rep hf
  obtain ⟨hL1, -, hL3⟩ := hE.lives n _ hV
  exact ⟨(base_name hE.rep hf).symm, hE.types n _ hV, hE.names n _ hV, hL1, hL3⟩

end ConLecheX86.F2.Prove.Head
