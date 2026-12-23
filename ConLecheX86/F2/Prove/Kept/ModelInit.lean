import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.M3k.Caches
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ModelInit

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept

/-! ## A zero word is "no entry" -/

/-! ## The three tables at the entry -/

theorem T12Rel.init {L2 : Lim2} {st : Store} {inLen : Nat} {us : List (BitVec 32)} {t1m t2m : SideImg}
    (hz4 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 4) 0#32 = 0#32)
    (hz5 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 5) 0#32 = 0#32)
    (hs1 : SideView st (fun _ => none) t1m) (hs2 : SideView st (fun _ => none) t2m)
    (hc1 : t1m.count = 0) (hc2 : t2m.count = 0) (hl1 : t1m.limit = L2.t1) (hl2 : t2m.limit = L2.t2) :
    T12Rel L2 (RState.init2 st inLen) us t1m t2m where
  t1 h hh hs := by
    rw [hz4 h hh hs]
    exact Memo.get?_empty
  t2 h hh hs := by
    rw [hz5 h hh hs]
    exact Memo.get?_empty
  side1 := by simpa [RState.init2, Memo.get?_empty] using hs1
  side2 := by simpa [RState.init2, Memo.get?_empty] using hs2
  cnt1 := by
    rw [hc1]; simp only [RState.cnt1, RState.init2, Memo.smallCount]
    first
    | simp [Std.HashMap.filter_empty]
    | exact (Nat.le_zero.mp (Std.HashMap.size_filter_le_size.trans (by simp))).symm
    | exact (Nat.le_zero.mp (Std.HashMap.size_empty ▸ Std.HashMap.size_filter_le_size)).symm
    | (have h0 := @Std.HashMap.size_filter_le_size; simp_all)
  cnt2 := by
    rw [hc2]; simp only [RState.cnt2, RState.init2, Memo.smallCount]
    first
    | simp [Std.HashMap.filter_empty]
    | exact (Nat.le_zero.mp (Std.HashMap.size_filter_le_size.trans (by simp))).symm
    | exact (Nat.le_zero.mp (Std.HashMap.size_empty ▸ Std.HashMap.size_filter_le_size)).symm
    | (have h0 := @Std.HashMap.size_filter_le_size; simp_all)
  lim1 := hl1
  lim2 := hl2
  t1dom h hs := by simp [RState.init2, Memo.get?_empty] at hs
  t2dom h hs := by simp [RState.init2, Memo.get?_empty] at hs

/-- **The X-map at the entry**: no key has a record (`xrec` is empty) and no slot is occupied. -/
theorem XRel.init {st : Store} {inLen : Nat} {t : XImg} (hok : XOK t) (hinv : XInv t)
    (hz : ∀ i, i < t.n → t.slot i = 0#64) (hlg : t.lg = xLogOfF2 inLen)
    (hlim : t.limit = 2 ^ xLogOfF2 inLen / 2) (hcount : t.count = 0) (htop : t.top = 1)
    (hrlim : t.rlim = cXrec) :
    XRel (RState.init2 st inLen) t :=
  ConLecheX86.Prove.Kept.XRel.of_empty rfl hok hinv hz hlg hlim hcount htop hrlim

/-- **The PAIR at the entry**: the model's map is empty and every word of every set is zero, so every set
decodes as `none`. -/
theorem PairRel.init {st : Store} {inLen : Nat} {p : PairImg} (hok : PairOK p)
    (hlg : p.lg = pairLogOf inLen) (hz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    PairRel (RState.init2 st inLen) p :=
  ConLecheX86.Prove.Kept.PairRel.of_empty rfl hok hlg hz

/-! ## The base case -/

theorem KRel.of_empty {L2 : Lim2} {σ : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg}
    {p : PairImg} (ht12 : T12Rel L2 σ us t1m t2m) (hx : σ.xrec = {})
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = σ.xLog) (hxlim : t.limit = 2 ^ σ.xLog / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = σ.xRecLim)
    (hp : σ.pair = {}) (hpok : PairOK p) (hplg : p.lg = σ.pairLog)
    (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    KRel L2 σ us t1m t2m t p where
  t12 := ht12
  x := ConLecheX86.Prove.Kept.XRel.of_empty hx hxok hxinv hxz hxlg hxlim hxcount hxtop hxrlim
  pair := ConLecheX86.Prove.Kept.PairRel.of_empty hp hpok hplg hpz

/-- **`KRel` at the checker's entry state**: the first one, from the zeroed areas `entry_layout` leaves
and the empty tables of `RState.init`. Every hypothesis is a fact about the entry's images, none about
the model: T1/T2 are the zero memo words of the expression nodes, the X-map has `count = 0`, `top = 1`
and every slot zero at the computed capacity, and the PAIR is all zeros at `pairLogOf`. -/
theorem KRel.init {L2 : Lim2} {st : Store} {inLen : Nat} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg}
    {p : PairImg}
    (hz4 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 4) 0#32 = 0#32)
    (hz5 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 5) 0#32 = 0#32)
    (hs1 : SideView st (fun _ => none) t1m) (hs2 : SideView st (fun _ => none) t2m)
    (hc1 : t1m.count = 0) (hc2 : t2m.count = 0) (hl1 : t1m.limit = L2.t1) (hl2 : t2m.limit = L2.t2)
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = xLogOfF2 inLen) (hxlim : t.limit = 2 ^ xLogOfF2 inLen / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = cXrec)
    (hpok : PairOK p) (hplg : p.lg = pairLogOf inLen) (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    KRel L2 (RState.init2 st inLen) us t1m t2m t p :=
  KRel.of_empty (T12Rel.init hz4 hz5 hs1 hs2 hc1 hc2 hl1 hl2) rfl hxok hxinv hxz hxlg hxlim hxcount hxtop hxrlim rfl hpok hplg hpz

end ConLecheX86.F2.Prove.Kept
