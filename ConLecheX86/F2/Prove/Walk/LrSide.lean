import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (LvOK u32Of)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (NaOK LxOK LxCells LxAcc poolBase poolWs bumpOf RecOK recN namesAt keyW lxWordsN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- What a call of `inst_lr` fixes of the level side: the constant node `L` = `const cn usn`, the recursor of names: ENV's image `e` and the word offset `o` of the
constant's record `c`; LX's base; the names `ks` and the levels `us`; where the names stand in the pool (`pa`, when `pooled`). -/
structure PinP where
  pin : BitVec 64
  L : Handle
  cn : Handle
  usn : Handle
  e : EnvImg
  o : Nat
  c : CInfoH
  lxb : BitVec 64
  us : List Handle
  pooled : Bool
  pa : Nat
  /-- the installed constants' level names, by the name's handle -/
  nmOf : Handle → Option (List Handle)

def PinP.ks (p : PinP) : List Handle := p.c.cv.lps

/-- The first pin. -/
def PinP.w0 (p : PinP) : BitVec 64 := if p.pooled then poolBase p.lxb + BitVec.ofNat 64 (4 * p.pa) else 0#64

/-- The four pins; the second is an address of the arena at `B`. -/
def PinP.words (p : PinP) (B : BitVec 64) : List (BitVec 64) :=
  [p.w0, B + BitVec.ofNat 64 (4 * (p.usn + 4)), keyW p.usn p.ks.length, BitVec.ofNat 64 p.L]

/-- The names stand in the pool where pin 0 says. -/
def PinOK (p : PinP) (ws : List (BitVec 64)) : Prop :=
  p.pooled = true → 1 ≤ p.pa ∧ RecOK (poolBase p.lxb) (poolWs ws) (bumpOf (poolWs ws)) (4 * (p.pa - 1)) ∧
    recN (poolWs ws) (4 * (p.pa - 1)) = p.ks.length ∧ namesAt (poolWs ws) p.pa p.ks.length = p.ks

structure PinFix (p : PinP) : Prop where
  rec_ : CRecOK p.e.ews p.e.et p.o p.c
  et : p.e.et ≤ p.e.ews.length
  eb : 0 < p.e.eb.toNat ∧ p.e.eb.toNat + 8 * p.e.ews.length ≤ 2 ^ 64
  ovl : p.e.n = 0
  o0 : p.o ≠ 0
  len : p.us.length = p.ks.length
  pos : 1 ≤ p.ks.length
  us0 : p.usn ≠ 0
  lxb : p.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64
  name : p.nmOf p.cn = some p.ks

/-- What holds at a store and its image; `nid`: not every name stands for itself (then the text does not enter the walk). -/
structure SideOK (p : PinP) (st : Store) (img : StoreImg2) (ws : List (BitVec 64)) : Prop where
  fix : PinFix p
  lv : LvOK p.ks p.us st = true
  view : st.viewE? p.L = some (.const p.cn p.usn)
  link : ConLecheX86.F2.Prove.Env.nw img.us p.cn = p.o
  lvls : st.viewLs? p.usn = some p.us
  lx : LxOK st p.lxb ws
  pin : PinOK p ws
  nid : lpIdPairs st p.ks p.us = false
  na : NaOK p.nmOf p.lxb ws

/-- A name node of a constant. -/
theorem const_name {st : Store} (hwf : st.WF) {h cn us : Handle} (hv : st.viewE? h = some (.const cn us)) : ∃ v, st.node? cn = some (.n v) := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hn : (st.decodeN cn).isSome := by
    cases h1 : st.decodeN cn <;> cases h2 : st.decodeLs us <;> simp_all [opt2]
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hn
  have hinv := ConLecheX86.Link.decodeN_inv hnm
  cases nm with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hinv⟩
  | str _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num _ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- Whether every name stands for itself is the same in a larger store. -/
theorem lpIdPairs_ext {st st' : Store} (hx : Ext st st') : ∀ {ks us : List Handle}, (∀ u ∈ us, (st.decodeL u).isSome) → lpIdPairs st' ks us = lpIdPairs st ks us
  | [], _, _ => by simp [lpIdPairs]
  | _ :: _, [], _ => by simp [lpIdPairs]
  | k :: ks, u :: us, h => by
    obtain ⟨v, hv⟩ : ∃ v, st.viewL? u = some v := by
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (h u (List.mem_cons_self ..))
      have hinv := ConLecheX86.Link.decodeL_inv hU
      cases U with
      | zero => exact ⟨_, hinv⟩
      | succ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | max _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | imax _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | param _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
    have ih := lpIdPairs_ext hx (ks := ks) (us := us) fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [lpIdPairs, hv, hx.viewL? hv, ih]

/-- The levels decode. -/
theorem lv_all {ks us : List Handle} {st : Store} (h : LvOK ks us st = true) (hl : us.length = ks.length) : ∀ u ∈ us, (st.decodeL u).isSome := by
  unfold ConLecheX86.Prove.F5c.LvOK at h
  rw [hl, Nat.min_self, ← hl, List.take_length] at h
  exact fun u hu => List.all_eq_true.mp h u hu

theorem SideOK.grow {p : PinP} {st st' : Store} {img img' : StoreImg2} {ws : List (BitVec 64)} (h : SideOK p st img ws) (hok : StoreImgOK2 st img)
    (hok' : StoreImgOK2 st' img') (hx : Ext st st') (hg : Grow2 img img') : SideOK p st' img' ws := by
  obtain ⟨v, hv⟩ := const_name hok.wf h.view
  exact ⟨h.fix, ConLecheX86.Prove.F5c.lvOK_ext hx h.lv, hx.viewE? h.view, by rw [ConLecheX86.F2.Prove.Env.nw_grow hok hg hv]; exact h.link,
    hx.viewLs? h.lvls, h.lx.grow ⟨hok.wf2, hok'.wf2, hx⟩, h.pin,
    by rw [lpIdPairs_ext hx (lv_all h.lv h.fix.len)]; exact h.nid, h.na⟩

/-- **The level side of a call of `inst_lr`.** -/
def lvSide [XHost] (p : PinP) : LvSide where
  ks := p.ks
  us := p.us
  pin := p.pin
  Img := List (BitVec 64)
  cells B S ws := LxCells S p.lxb ws ∗ ((p.pin ↦₆₄* p.words B) ∗ EnvCells S p.e)
  ok := SideOK p
  acc _ S _ := LxAcc S p.lxb ∧ RdOK p.pin 32 ∧ EnvAcc p.e
  lv h := h.lv
  grow h hok hok' hx hg := h.grow hok hok' hx hg

end ConLecheX86.F2.Prove.Walk.Lr
