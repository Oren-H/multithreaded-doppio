import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCuts
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Cnt
import ConLecheX86.F2.Prove.Store.AppKeep

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.F2.Prove.Store (AppKeep)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText IntText digitsValue IsDigit)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

theorem digits_ge (ds : List UInt8) : ∀ a : Nat, a * 10 ^ ds.length ≤ ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a := by
  induction ds with
  | nil => intro a; simp
  | cons d ds ih =>
    intro a
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.le_trans ?_ (ih _)
    calc a * (10 ^ ds.length * 10) = (10 * a) * 10 ^ ds.length := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A number below `10 ^ k` has at most `k` digits and a sign. -/
theorem number_len {s : List UInt8} {v k : Nat} (h : NumberText s (v : Int)) (hv : v < 10 ^ k) (hk : 1 ≤ k) : s.length ≤ k + 1 := by
  have hint : ∀ {t : List UInt8} {n : Nat}, IntText t n → n < 10 ^ k → t.length ≤ k := by
    intro t n ht hn
    cases ht with
    | zero => simpa using hk
    | @digits d ds h1 h2 h3 =>
      have h1' : 0x31 ≤ d.toNat := UInt8.le_iff_toNat_le.1 h1
      have hge := digits_ge ds (10 * 0 + (d.toNat - 0x30))
      have hle : 10 ^ ds.length ≤ digitsValue (d :: ds) := by
        refine Nat.le_trans ?_ hge
        exact Nat.le_mul_of_pos_left _ (by omega)
      have hlt := (Nat.pow_lt_pow_iff_right (a := 10) (by decide)).1 (Nat.lt_of_le_of_lt hle hn)
      rw [List.length_cons]; omega
  generalize hz : (v : Int) = z at h
  cases h with
  | nonneg hi => have := hint hi (by omega); omega
  | neg hi =>
    rename_i n
    have := hint hi (by have : n = 0 := by omega
                        subst this; exact Nat.pow_pos (by decide))
    rw [List.length_cons]; omega

variable {V : Tables2} {W : RestView} [XHost]

/-- **The counter behind a string name.** -/
theorem cnt_str {x : LsArgs V (withTab W)} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} (h : LoopCnt x j q g)
    (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {sI sP : List UInt8} {M P J L : Nat} (hI : NumberText sI (M : Int)) (hM : M < 2 ^ 32)
    (hP : NumberText sP (P : Int)) (hPM : P < M) (hJ : (kdPre sI none ++ sP ++ kStrStr).length = J)
    (hl : off x.ls (j + 1) = off x.ls j + (J + L + 4)) (hq : StoreImgOK2 p.st q.img) {y : String} (hy : (utf8Bytes y).length = L)
    {st1 st' : Store} {img1 img' : StoreImg2} {s1 h' hp : Handle} (h1 : p.st.internSC2 y = some (s1, st1))
    (h2 : st1.mkNStr2 hp s1 = some (h', st')) (hq' : StoreImgOK2 st' img') (k1 : AppKeep q.img img1) (k2 : AppKeep img1 img') :
    CntOK x.ls (j + 1) img'.top img'.limit (img'.tapp.limit - img'.tapp.count) q.ids.ne q.ids.cap (g.cnt - BitVec.ofNat 64 (L / 16 + 6)) := by
  have hL : (enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  have l1 := number_len hI (k := 10) (by omega) (by decide)
  have l2 := number_len hP (k := 10) (by omega) (by decide)
  have hJ' : J = 28 + sI.length + sP.length := by
    rw [← hJ]; simp only [kdPre, kIn, kStrPre, kStrStr, List.length_append, List.length_cons, List.length_nil]; omega
  have hs := off_succ hj
  obtain ⟨t1, c1⟩ := internC2_top h1
  obtain ⟨t2, c2⟩ := intern2_top h2
  have hy' : y.utf8ByteSize = L := by rw [← hy, utf8Bytes]; rfl
  have u1 : (Node.s y).units = 2 * (2 + (L + 7) / 8) := by rw [← hy']; rfl
  have u2 : (Node.n (.str hp s1)).units = 6 := rfl
  rw [u1] at t1; rw [u2] at t2
  refine CntOK.sub (L / 16 + 6) h hL hj (by omega) fun _ => ⟨by omega, ?_, ?_, ?_, by omega⟩
  · rw [hq'.limit, hq.limit, c2, c1]
  · rw [hq'.top, hq.top]; omega
  · rw [k2.1, k2.2, k1.1, k1.2]; omega

/-- **The counter behind a numbered name.** -/
theorem cnt_num {x : LsArgs V (withTab W)} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} (h : LoopCnt x j q g)
    (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {sI sK sP : List UInt8} {M P J K : Nat} (hI : NumberText sI (M : Int)) (hM : M < 2 ^ 32)
    (hP : NumberText sP (P : Int)) (hPM : P < M) (hK : NumberText sK (K : Int)) (hK19 : K < 10 ^ 19)
    (hJ : (kdPre sI (some (sK, K)) ++ sP).length = J)
    (hl : off x.ls (j + 1) = off x.ls j + (J + 3)) (hq : StoreImgOK2 p.st q.img)
    {st' : Store} {img' : StoreImg2} {h' hp : Handle}
    (h2 : p.st.mkNNum2 hp K = some (h', st')) (hq' : StoreImgOK2 st' img') (k2 : AppKeep q.img img') :
    CntOK x.ls (j + 1) img'.top img'.limit (img'.tapp.limit - img'.tapp.count) q.ids.ne q.ids.cap (g.cnt - 3#64) := by
  have hL : (enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  have l1 := number_len hI (k := 10) (by omega) (by decide)
  have l2 := number_len hP (k := 10) (by omega) (by decide)
  have l3 := number_len hK hK19 (by decide)
  have hJ' : J = 6 + sI.length + kNumI.length + sK.length + kPre.length + sP.length := by
    rw [← hJ]; simp only [kdPre, kIn, List.length_append, List.length_cons, List.length_nil]
  have e1 : kNumI.length = 12 := rfl
  have e2 : kPre.length = 7 := rfl
  have hs := off_succ hj
  obtain ⟨t2, c2⟩ := intern2_top h2
  have u2 : (Node.n (.num hp K)).units = 8 := rfl
  rw [u2] at t2
  refine CntOK.sub 3 h hL hj (by omega) fun _ => ⟨by omega, ?_, ?_, ?_, by omega⟩
  · rw [hq'.limit, hq.limit, c2]
  · rw [hq'.top, hq.top]; omega
  · rw [k2.1, k2.2]; omega

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
