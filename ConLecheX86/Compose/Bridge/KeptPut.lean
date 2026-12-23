import ConLecheX86.Prove.View.RBits
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.Compose.Bridge.KeptPutFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.XPutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.Prove.Kept.LocTie
import ConLecheX86.Prove.Kept.PutOK
import ConLecheX86.M3k.Fresh

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open ConLecheX86.Prove.Kept.Fresh (FArgs fCells freshStore FreshWords FreshW NameOK)

namespace ConLecheX86.Compose.Bridge.Kept

/-! ## Words and stores -/

theorem putWords_refl (st : Store) (ws : List (BitVec 64)) : PutWords st ws ws := ⟨rfl, fun _ => Or.inl rfl⟩

theorem putWords_of_freshW {st : Store} {ws ws' : List (BitVec 64)} (h : FreshW st ws ws') :
    PutWords st ws ws' :=
  ⟨h.1, fun j => (h.2 j).elim Or.inl (fun hj => Or.inr (Or.inl hj))⟩

theorem storePut_refl (st : Store) (img : StoreImg) : StorePut st st img img := ⟨rfl, rfl, putWords_refl _ _⟩

theorem ext_of_res {st st' : Store} (h : st' = { st with res := st'.res }) : st.Ext st' := by
  rw [h]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

theorem isE_res {st st' : Store} (h : st' = { st with res := st'.res }) {k : Nat} : IsE st' k ↔ IsE st k := by
  rw [h]; exact Iff.rfl

theorem envV_ovl_nil {fe : EnvV} (h : fe.ovl = []) : ({ fe with ovl := [] } : EnvV) = fe := by
  cases fe
  simp only at h
  subst h
  rfl

/-! ## The model state after a put -/

/-- The shape of a put's model state (`PutStep`'s second part). -/
def PutShape (σ σ' : RState) : Prop :=
  σ' = { σ with store := σ'.store, t1 := σ'.t1, t2 := σ'.t2, xrec := σ'.xrec, pair := σ'.pair,
                loc := σ'.loc }

theorem putShape_refl (σ : RState) : PutShape σ σ := rfl

theorem freshFor_shape {s s1 : RState} {fe : EnvV} {k : Handle} (h : s.freshFor fe k = some s1) :
    s1 = { s with store := s1.store } := by
  rw [M.freshFor_def] at h
  split at h
  · cases h; rfl
  · rw [fresh_eq] at h
    obtain ⟨st1, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

theorem memoLive_iff (σ : RState) : MemoLive σ ↔ Live' σ :=
  ⟨fun h e sl k v hk => h e sl k v (by cases sl <;> exact hk),
    fun h e sl k v hk => h e sl k v (by cases sl <;> exact hk)⟩

/-! ## The knot's memory at a put -/

theorem area48 {lo R : BitVec 64} (h : lo.toNat + 48 ≤ R.toNat) :
    memRegion lo (R.toNat - lo.toNat) =
      (memRegion (R - 48#64) (R.toNat - (R - 48#64).toNat) ∗
        memRegion lo ((R - 32#64 - 16#64).toNat - lo.toNat)) := by
  have hR := R.isLt
  have e1 : (R - 48#64).toNat = R.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (R - 32#64 - 16#64).toNat = R.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, show R.toNat - (R.toNat - 48) = 48 by omega]
  exact ConLecheX86.Compose.Bridge.area_split (d := 48) h

/-- **A unary write leaves T15's three state parts** (`loc`, `lgen`, `localLog`), which is what `LocRel.of_eq`
asks: `putURaw` touches the memo tables only. Same case split as `putU_store` above. -/
theorem putURaw_loc (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).loc = s.loc ∧ (s.putURaw e sl k v).lgen = s.lgen ∧
      (s.putURaw e sl k v).localLog = s.localLog := by
  cases e <;> cases sl <;> (try exact ⟨rfl, rfl, rfl⟩) <;>
    (simp only [RState.putURaw, RState.xPut]; split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩)

theorem geom_of_put {st st' : Store} {img img' : StoreImg} (h : StorePut st st' img img') : Geom img img' := by
  obtain ⟨-, hi, hw⟩ := h
  rw [hi]
  exact ⟨hw.1, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stackArea_top [XHost] {lo r : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat) :
    StackArea (r - BitVec.ofNat 64 n) r := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr := r.isLt
  have e : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [e]; omega, h2, ?_⟩
  have hw := h3.sub (r.toNat - n - lo.toNat) (r.toNat + 8 - (r - BitVec.ofNat 64 n).toNat) (by rw [e]; omega)
  have ea : lo + BitVec.ofNat 64 (r.toNat - n - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [e]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rwa [ea] at hw

variable {V : KView} [XHost]

/-! ## `kr_x_put` -/

omit [XHost] in
theorem putK_geom (t : XImg) (k h v : Nat) :
    (t.putK k h v).mbase = t.mbase ∧ (t.putK k h v).slots.length = t.slots.length ∧
      (t.putK k h v).rbase = t.rbase ∧ (t.putK k h v).recs.length = t.recs.length := by
  unfold XImg.putK
  split
  · exact ⟨rfl, rfl, rfl, XImg.setRec_length _ _ _ _⟩
  · split
    · refine ⟨rfl, List.length_set .., rfl, ?_⟩
      simp only [XImg.setRec_length, List.length_set]
    · exact ⟨rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem xslot_kept' {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) : (slotOfF f).kept e = true :=
  xslot_slot_kept hk

/-! ## `kr_type_put`, at the joined contract -/

end ConLecheX86.Compose.Bridge.Kept
