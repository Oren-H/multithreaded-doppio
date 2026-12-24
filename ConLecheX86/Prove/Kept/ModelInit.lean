import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.M3k.Caches

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.PairHome (HRel HImg)

namespace ConLecheX86.Prove.Kept

/-! ## A zero word is "no entry" -/

/-- The low half of a zero word is no entry. -/
theorem dec32_lo32_zero : dec32 (lo32 0#64) = none := rfl

/-- The high half of a zero word is no entry. -/
theorem dec32_hi32_zero : dec32 (hi32 0#64) = none := rfl

/-- A probe of an X-map whose slots are all empty answers nothing: `XInv.find_none`'s hypothesis is
vacuous, since no slot is occupied. -/
theorem XImg.find_of_zero_slots {t : XImg} (hok : XOK t) (hinv : XInv t)
    (hz : ∀ i, i < t.n → t.slot i = 0#64) (h : Nat) : t.find h = none :=
  XInv.find_none hinv fun i hi hne => absurd (hz i hi) hne

/-! ## The three tables at the entry -/

theorem T12Rel.init {st : Store} {inLen : Nat} {ws : List (BitVec 64)}
    (hz : ∀ h, IsE st h → ws.getD (h + 2) 0#64 = 0#64) :
    T12Rel (RState.init st inLen) ws where
  t1 h hh := by
    rw [hz h hh, dec32_lo32_zero]
    exact Memo.get?_empty
  t2 h hh := by
    rw [hz h hh, dec32_hi32_zero]
    exact Memo.get?_empty
  t1dom h hs := by simp [RState.init, Memo.get?_empty] at hs
  t2dom h hs := by simp [RState.init, Memo.get?_empty] at hs

/-- **The X-map at any state with no X-record**: `xrec` is empty and no
slot is occupied. The geometry is the state's own (`xLog`, `xRecLim`), so the same lemma serves the entry and the
state after the zero step, where `RState.flushT` has emptied `xrec` and kept the sizes. -/
theorem XRel.of_empty {σ : RState} {t : XImg} (hx : σ.xrec = {}) (hx2 : σ.xrec2 = {}) (hm2 : t.m2 = ∅) (hoff : t.off2 = σ.x2Off) (hok : XOK t) (hinv : XInv t)
    (hz : ∀ i, i < t.n → t.slot i = 0#64) (hlg : t.lg = σ.xLog)
    (hlim : t.limit = 2 ^ σ.xLog / 2) (hcount : t.count = 0) (htop : t.top = 1)
    (hrlim : t.rlim = σ.xRecLim) :
    XRel σ t where
  ok := hok
  inv := hinv
  lg := hlg
  limit := hlim
  top := by lia
  rlim := hrlim
  size := by rw [hcount, hx]; exact Std.HashMap.size_empty
  map h _ := by
    rw [XImg.find_of_zero_slots hok hinv hz h, Option.map_none, hx]
    exact Std.HashMap.getElem?_empty
  big h _ := by rw [hx]; exact Std.HashMap.getElem?_empty
  two := hm2.trans hx2.symm
  twoNe h v e := by rw [hm2] at e; exact absurd (e.symm.trans (ConLecheX86.Model.FormSets.look_empty h)) (by simp)
  off := hoff

/-- **The X-map at the entry**: no key has a record (`xrec` is empty) and no slot is occupied. -/
theorem XRel.init {st : Store} {inLen : Nat} {t : XImg} (hm2 : t.m2 = ∅) (hoff : t.off2 = false) (hok : XOK t) (hinv : XInv t)
    (hz : ∀ i, i < t.n → t.slot i = 0#64) (hlg : t.lg = xLogOf inLen)
    (hlim : t.limit = 2 ^ xLogOf inLen / 2) (hcount : t.count = 0) (htop : t.top = 1)
    (hrlim : t.rlim = cXrec) :
    XRel (RState.init st inLen) t :=
  XRel.of_empty rfl rfl hm2 hoff hok hinv hz hlg hlim hcount htop hrlim

/-- **The pairs' table at any state with no set in use**: every word of every set is zero, so every set
decodes as `none`; the second home stands for the model's. -/
theorem PairRel.of_empty {σ : RState} {p : PairImg} {h : HImg} (hp : σ.pair = {}) (hok : PairOK p) (hrel : HRel h σ.second) (hnum : h.num = σ.pnum)
    (hat : σ.pair2At ≤ σ.pnum) (hlg : p.lg = σ.pairLog) (hz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    PairRel σ p h where
  ok := ⟨hok, hrel, fun o ho => ⟨false, 0, by decide, by
    show (p.word (2 * o + 1)).toNat % 2 ^ 32 = _
    rw [hz _ (by have : o < 2 * p.n := ho; lia)]; rfl⟩⟩
  lg := hlg
  num := hnum
  at2 := hat
  sets j hj := by
    rw [PairImg.decSet_def, if_pos (And.intro (hz (4 * j) (by lia)) (hz (4 * j + 2) (by lia))), hp]
    exact Std.HashMap.getElem?_empty
  big _ _ := by rw [hp]; exact Std.HashMap.getElem?_empty
  zero o ho _ := hz (2 * o + 1) (by lia)

/-- **The PAIR at the entry**: the model's map is empty and every word of every set is zero, so every set
decodes as `none`. -/
theorem PairRel.init {st : Store} {inLen : Nat} {p : PairImg} {h : HImg} (hok : PairOK p) (hrel : HRel h ∅) (hnum : h.num = 1)
    (hlg : p.lg = pairLogOf inLen) (hz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    PairRel (RState.init st inLen) p h :=
  PairRel.of_empty rfl hok hrel hnum (Nat.zero_le _) hlg hz

/-! ## The base case -/

theorem KRel.of_empty {σ : RState} {ws : List (BitVec 64)} {t : XImg} {p : PairImg} {h : HImg}
    (ht12 : T12Rel σ ws) (hx : σ.xrec = {}) (hx2 : σ.xrec2 = {}) (hm2 : t.m2 = ∅) (hoff : t.off2 = σ.x2Off)
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = σ.xLog) (hxlim : t.limit = 2 ^ σ.xLog / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = σ.xRecLim)
    (hp : σ.pair = {}) (hpok : PairOK p) (hrel : HRel h σ.second) (hnum : h.num = σ.pnum) (hat : σ.pair2At ≤ σ.pnum)
    (hplg : p.lg = σ.pairLog) (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    KRel σ ws t p h where
  t12 := ht12
  x := XRel.of_empty hx hx2 hm2 hoff hxok hxinv hxz hxlg hxlim hxcount hxtop hxrlim
  pair := PairRel.of_empty hp hpok hrel hnum hat hplg hpz

/-- **`KRel` at the checker's entry state**: the first one, from the zeroed areas `entry_layout` leaves
and the empty tables of `RState.init`. Every hypothesis is a fact about the entry's images, none about
the model: T1/T2 are the zero memo words of the expression nodes, the X-map has `count = 0`, `top = 1`
and every slot zero at the computed capacity, and the PAIR is all zeros at `pairLogOf`. -/
theorem KRel.init {st : Store} {inLen : Nat} {ws : List (BitVec 64)} {t : XImg} {p : PairImg} {h : HImg}
    (hwz : ∀ h, IsE st h → ws.getD (h + 2) 0#64 = 0#64) (hm2 : t.m2 = ∅) (hoff : t.off2 = false)
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = xLogOf inLen) (hxlim : t.limit = 2 ^ xLogOf inLen / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = cXrec)
    (hpok : PairOK p) (hrel : HRel h ∅) (hnum : h.num = 1)
    (hplg : p.lg = pairLogOf inLen) (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    KRel (RState.init st inLen) ws t p h :=
  KRel.of_empty (T12Rel.init hwz) rfl rfl hm2 hoff hxok hxinv hxz hxlg hxlim hxcount hxtop hxrlim rfl hpok hrel hnum (Nat.zero_le _) hplg hpz

end ConLecheX86.Prove.Kept
