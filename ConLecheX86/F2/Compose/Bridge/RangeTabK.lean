import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Prove.Head.RangeK
import ConLecheX86.F2.Prove.Walk.WnAgain
import ConLecheX86.Hand.Kept.WnStep
import ConLecheX86.Hand.Kept.DoorEach

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge.RangeKnotW (argsDecW)
open ConLecheX86.F2.Prove.Head (WMem TabTrue numOf Covers hsOf sizeMark ClosedCs TabAfter rangeNK rangeShK ShA KSet KSetE KNoGen0 kset_shut kcells_opener)
open ConLecheX86.F2.Prove.Walk (Shut)
open ConLecheX86.F2.Prove.Walk.Range (markOf arrOf lowCells lowCells_join)
open ConLecheX86.F2.Prove.Walk.Wn (rangeWC rangeSC NumSt NumOK NumK NumCells NumIn NumOut NumReady NInv Fits nextNum numW numW_toNat numW_inj numW_zero numW_pred oWn wnWords)
open ConLecheX86.Prove.Walk (StampsLe)

namespace ConLecheX86.F2.Compose.Bridge.RangeTabK

/-- The kept cells that a call of the substitution walk does not name, over the map. -/
def keptOthersW (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗ LitCell S k.lr ∗ ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m

/-- The walk's words in the kept image: the older table with its generation, the scratch words. -/
def walkW (S : BitVec 64) (k : KeptW) : SepProp :=
  walkCellsW S k ∗ ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48)

theorem sepNum (a b c d e f w1 w2 w3 i1 i2 i3 u1 u2 u3 u4 u5 u6 u7 i4 m0 n mr : SepProp) :
    (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ w1 ∗ w2 ∗ w3 ∗ i1 ∗ i2 ∗ i3 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ i4 ∗ (m0 ∗ n) ∗ mr) =
      ((a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ i3 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7) ∗ mr ∗ m0 ∗ ((w1 ∗ w2 ∗ w3) ∗ i1 ∗ i2 ∗ i4) ∗ n) := by
  ac_rfl

/-- **The kept cells, by what the call names**: the others, the memo field's rest, its cells without the number's, the walk's words, the number's. -/
theorem kept_open (M : LMap) (S B : BitVec 64) (k : KeptW) : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
    (keptOthersW M S k ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 S k.mem ∗ walkW S k ∗
      NumCells S k.mem.num.1) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW ConLecheX86.F2.Prove.View.irTailW
  rw [ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split, ConLecheX86.F2.Prove.Kept.MemoTable.tblCells_split]
  exact sepNum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem sepNum2 (o mr m0 w a b c d : SepProp) : (o ∗ mr ∗ m0 ∗ w ∗ a ∗ b ∗ c ∗ d) = ((o ∗ mr ∗ m0 ∗ w ∗ c ∗ d) ∗ a ∗ b) := by ac_rfl

theorem sepOpen (o mr d e m0 w a b c : SepProp) : (o ∗ mr ∗ ((d ∗ e) ∗ m0) ∗ w ∗ a ∗ b ∗ c) = (e ∗ o ∗ mr ∗ (d ∗ m0) ∗ w ∗ a ∗ b ∗ c) := by ac_rfl

/-- **The walk's number and its table in the whole view's kept image.** -/
def wmW [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) : WMem (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  gen k := numW (KeptW.mem k).num.1.num
  old k := numW (KeptW.mem k).num.1.old
  walk k := ((KeptW.mem k).num.1.wn, (KeptW.mem k).num.1.wk)
  rest S _ k := keptOthersW M S k ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S (KeptW.mem k) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 S (KeptW.mem k) ∗ walkW S k ∗
    ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* (KeptW.mem k).num.1.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells S (KeptW.mem k).num.1.wk
  cells S B k := by
    refine (kept_open M S B k).trans ?_
    unfold NumCells
    exact sepNum2 _ _ _ _ _ _ _ _
  rest0 S _ k := keptOthersW M S k ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S (KeptW.mem k) ∗ (ConLecheX86.Hand.Kept.WkTab.doorReg S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S (KeptW.mem k)) ∗ walkW S k ∗
    ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* (KeptW.mem k).num.1.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells S (KeptW.mem k).num.1.wk
  opener S _ k := sepOpen _ _ _ _ _ _ _ _ _

theorem numOf_numW {N : Nat} (h : N < 2 ^ 16) : numOf (numW N) = N := by
  unfold numOf; rw [numW_toNat h]; lia

variable [XHost]

/-- The number's state in the image. -/
abbrev numI {M : LMap} {L2 : Lim2} {L : WholeLaws L2} (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) : NumSt := (KeptW.mem x.kept).num.1

/-- The numbers at the entry against the image's: the same, with no values in front; or one back, behind a walk over all the values. -/
def InOK {M : LMap} {L2 : Lim2} {L : WholeLaws L2} (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA) (c : NumSt) : Prop :=
  (a.a.lows = [] ∧ c = numI a.x) ∨
    (c = { numI a.x with num := (numI a.x).num - 1, old := 0 } ∧ 1 ≤ (numI a.x).num ∧ (∀ v ∈ a.a.all, (a.σ.store.decodeE v.toNat).isSome) ∧
      a.a.all.length < 2 ^ 16 ∧ 4 * a.a.all.length ≤ a.a.top.toNat ∧ NInv (hsOf a.a.all) a.a.all.length a.a.all.length a.σ.store (numI a.x).num (numI a.x).wn ∧
      ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf a.a.all) a.a.all.length a.a.all.length a.σ.store (numI a.x).num (numI a.x).wk)

def tabK (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (lows : List (BitVec 32)) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (en : BitVec 32) : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA × NumSt) where
  pre p t := KSetE (wmW M L) p.1.S p.1.B p.1.x (numW p.2.num) (numW p.2.old) en ∗ ConLecheX86.Prove.F7.KnotWords p.1.S p.1.lim p.1.φ p.1.e ∗ p.1.a.xcells ∗
    memRegion p.1.lo (t.regs.rsp.toBitVec.toNat - p.1.lo.toNat)
  args p t := (t.regs.r14.toBitVec = p.1.S ∧ t.regs.r15.toBitVec = p.1.B ∧ ConLecheX86.Prove.F7.RangeA.regs p.1.σ p.1.a.toRangeA t ∧
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.fe p.1.x p.1.σ ∧ p.1.φ ≤ ConLecheX86.Prove.F7.fuelTop ∧
      p.1.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ p.1.lim.toNat ∧ p.1.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat) ∧
    Covers p.1.σ.store p.1.a.e p.1.a.cs.length ∧ (p.1.a.d = 0 ∧ ∀ v ∈ p.1.a.cs, p.1.σ.store.lbr v.toNat = 0) ∧ InOK p.1 p.2 ∧
    t.regs.rsp.toBitVec.toNat = p.1.lo.toNat + dd ∧ p.1.a.lows = lows ∧ p.1.σ.store = st0 ∧ p.1.x.tv = vi0 ∧ p.1.x.kept.mem = g0
  post p t s := ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L), ∃∗ c' : NumSt, ∃∗ φ' : Nat,
    ⌜(Red.instRevRangeF2 p.1.a.e p.1.a.args 0 p.1.a.cs.length p.1.a.d p.1.σ = .ok (v, σ') ∧ ConLecheX86.Prove.F7.resH v σ' s ∧
        KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.x x' ∧
        p.1.σ.store.Ext σ'.store ∧ φ' ≤ p.1.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept p.1.σ.store σ'.store p.1.x.img x'.img) ∧
      (numI x').old = c'.old ∧
      ((c'.num = p.2.num ∧ ((numI x').wn, (numI x').wk) = ((numI p.1.x).wn, (numI p.1.x).wk) ∧ (numI x').num = (numI p.1.x).num) ∨
        (240 ≤ (sizeMark p.1.x.img.us p.1.a.e).toNat ∧ (c'.num = nextNum p.2.num ∨ (en ≠ 2#32 ∧ c'.num = nextNum (nextNum p.2.num))) ∧ (numI x').num = c'.num ∧
          NInv (hsOf p.1.a.all) p.1.a.all.length p.1.a.all.length σ'.store c'.num (numI x').wn ∧
          ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf p.1.a.all) p.1.a.all.length p.1.a.all.length σ'.store c'.num (numI x').wk))⌝ ∗
    (KSet (wmW M L) p.1.S p.1.B x' (numW c'.num) (numW c'.old) ∗ ConLecheX86.Prove.F7.KnotWords p.1.S p.1.lim φ' p.1.e ∗ p.1.a.xcells ∗
      memRegion p.1.lo (t.regs.rsp.toBitVec.toNat - p.1.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc p t := KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.S p.1.B p.1.x ∧ p.1.a.xacc ∧ StackArea p.1.lo t.regs.rsp.toBitVec

omit [XHost] in
theorem sepNum4 (A B C D o mr r m0 w a b c d e : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ (o ∗ mr ∗ (r ∗ m0) ∗ w ∗ c ∗ d)) ∗ e ∗ a ∗ b) = (A ∗ B ∗ C ∗ D ∗ o ∗ mr ∗ (r ∗ e) ∗ m0 ∗ w ∗ a ∗ b ∗ c ∗ d) := by ac_rfl

omit [XHost] in
theorem kset_open (M : LMap) {L2 : Lim2} [XHost] (L : WholeLaws L2) (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (c : NumSt) (en : BitVec 32)
    (hw : c.wn = (numI x).wn) (hk : c.wk = (numI x).wk) : KSetE (wmW M L) S B x (numW c.num) (numW c.old) en =
      (ConLecheX86.Prove.Store.StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ wEnvCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        keptOthersW M S x.kept ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S (KeptW.mem x.kept) ∗ ConLecheX86.Hand.Kept.WkTab.doorCellsE S en ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S (KeptW.mem x.kept) ∗
          walkW S x.kept ∗ NumCells S c) := by
  unfold NumCells
  rw [hw, hk]
  exact sepNum4 _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The image's number behind the call: the cells' state when a number was opened, else the image's own with the older number of the cells. -/
theorem num_after {M : LMap} {L2 : Lim2} {L : WholeLaws L2} {a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA} {c c' : NumSt} (h : InOK a c) {P Q : Prop}
    (ho : c' = c ∨ c' = { c with old := c.num } ∨ (P ∧ NumOK c' ∧ Q)) : ∃ nk : NumK, nk.1.old = c'.old ∧ nk.1.wn = c'.wn ∧ nk.1.wk = c'.wk ∧
      ((c'.num = c.num ∧ (nk.1.wn, nk.1.wk) = ((numI a.x).wn, (numI a.x).wk) ∧ nk.1.num = (numI a.x).num) ∨ (P ∧ nk.1.num = c'.num ∧ Q)) := by
  have hn : NumOK (numI a.x) := (KeptW.mem a.x.kept).num.2
  rcases ho with rfl | rfl | ⟨h1, h2, h3⟩
  · rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨(KeptW.mem a.x.kept).num, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨{ numI a.x with old := 0 }, ⟨hn.num, Nat.zero_le _, hn.len, hn.fresh, hn.wk⟩⟩, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  ·
    rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨⟨{ numI a.x with old := (numI a.x).num }, ⟨hn.num, Nat.le_refl _, hn.len, hn.fresh, hn.wk⟩⟩, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨{ numI a.x with old := (numI a.x).num - 1 }, ⟨hn.num, Nat.sub_le _ _, hn.len, hn.fresh, hn.wk⟩⟩, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨⟨c', h2⟩, rfl, rfl, rfl, .inr ⟨h1, rfl, h3⟩⟩

theorem InOK.wn {M : LMap} {L2 : Lim2} {L : WholeLaws L2} {a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA} {c : NumSt} (h : InOK a c) :
    c.wn = (numI a.x).wn := by
  rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> rfl

theorem InOK.wk {M : LMap} {L2 : Lim2} {L : WholeLaws L2} {a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA} {c : NumSt} (h : InOK a c) :
    c.wk = (numI a.x).wk := by
  rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> rfl

/-- **The next number's slots are the walk's answers**: none carries it, or the number is one back behind a walk over all the values. -/
theorem InOK.ready {M : LMap} {L2 : Lim2} {L : WholeLaws L2} {a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA} {c : NumSt} (h : InOK a c) :
    NumReady (hsOf a.a.all) a.a.all.length a.a.all.length a.σ.store c := by
  have hn : NumOK (numI a.x) := (KeptW.mem a.x.kept).num.2
  rcases h with ⟨-, rfl⟩ | ⟨rfl, h1, -, -, -, h4, h5⟩
  · exact hn.ready
  · exact NumReady.again hn h1 h4 h5

set_option maxHeartbeats 8000000 in
/-- **From the native contract.** -/
theorem tabK_of (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm nd dd : Nat} {entry : Int64} (lows : List (BitVec 32)) (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (en : BitVec 32) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 64 ≤ nd)
    (h : (ConLecheX86.Compose.Bridge.withArea
      (rangeSC (ConLecheX86.Hand.Kept.WkTab.doorT (ConLecheX86.F2.Prove.Kept.MemoTable.imTD
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) en) dm dd lows en) dd).Meets 0 entry) :
    (tabK M L nd dd lows st0 vi0 g0 en).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  rintro ⟨y, c⟩ t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, hregs, hrep, -, hslack, hneed⟩, hcov, hclo, hin, hdd, hlows, hst0, hvi0, hg0⟩ := hargs
  dsimp only at h14 h15 hregs hrep hslack hneed hcov hclo hin hdd hlows hst0 hvi0 hg0
  obtain ⟨hdi, hsi, hdx, hcx, htop, hde, hda⟩ := id hregs
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, hxacc, harea⟩ := hacc
  dsimp only at hsa hta hea hra hka hxacc harea
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  have hAD := argsDecW (st := y.σ.store) y.a.cs E hda
  have hall : y.a.all = lows ++ y.a.cs := by rw [ShA.all, hlows]
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  have hta' : ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc y.S y.x.kept.mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'
  refine ⟨(⟨⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem), (y.a.cs.map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
      y.a.cs, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, KeptW.gen y.x.kept, y.lim, KeptW.irTop y.x.kept,
      KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩, c, y.a.cs.length, y.a.all.length⟩, y.lo),
    wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ keptOthersW M y.S y.x.kept ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [tabK, ConLecheX86.Compose.Bridge.withArea, rangeSC, rangeWC, ConLecheX86.F2.Prove.Walk.Range.rangeC,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.Hand.Kept.WkTab.doorT, ConLecheX86.F2.Prove.Kept.MemoTable.imTD,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ShA.xcells, hall, lowCells_join,
      ConLecheX86.F2.Prove.Walk.Range.Cells]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, kset_open M L y.S y.B y.x c en hin.wn hin.wk]
    simp only [walkW, walkCellsW]
    xentU
  ·
    have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    have hdd' : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + dd := hdd
    have hready := hin.ready
    rw [hall] at hready
    refine ⟨⟨⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, hAD, hdx, ?_, ?_, ?_, hk.walkLen,
      hxi, hk.stamps, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, .inr (Nat.le_refl _)⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ConLecheX86.F2.Compose.Bridge.RangeKnotWM.shutAt_of_closed (a := y.a.toRangeA) (σ := y.σ) rfl rfl hregs hclo.2 (.inl hclo.1) (lbr_spec hso.wf hE).1⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hsi]; exact htop
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hde).2.2
    · rw [hdi]; exact hE
    · show 4816 + dm ≤ y.lim.toNat
      lia
    · lia
    · lia
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 4816 + dm ≤ dd + y.lim.toNat
      lia
    · exact ConLecheX86.Link.Head.bounded_iff.mpr (Nat.le_trans (ConLecheX86.Link.Head.bounded_iff.mp (hcov E hE)) (Nat.le_add_left _ _))
    · show y.a.cs.length ≤ y.a.all.length
      rw [hall, List.length_append]; exact Nat.le_add_left _ _
    · show NumReady (arrOf (lows ++ y.a.cs)) (lows ++ y.a.cs).length y.a.all.length y.σ.store c
      rw [hall]; exact hready
    · rcases hin with ⟨h1, -⟩ | ⟨-, -, h4, h5, h6, -⟩
      · exact .inl (hlows ▸ h1)
      · rw [hall] at h4 h5 h6
        have hx : y.a.xacc := hxacc
        unfold ShA.xacc at hx
        rw [hall] at hx
        refine .inr ⟨h5, ⟨_, argsDecW (st := y.σ.store) (lows ++ y.a.cs) E h4⟩, ?_, ?_⟩
        · rw [hsi]; exact h6
        · rw [hsi]; exact hx
    · show ConLecheX86.F2.Prove.Walk.Wn.NumGeom t.noMem.regs.r14.toBitVec
      rw [h14]; exact hta'.num.2.1
    · lia
    · lia
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨⟨?_, ⟨hta, by
      show ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc t.noMem.regs.r14.toBitVec _
      rw [h14]; exact hta'⟩, ?_, ?_⟩, ?_⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.a.cs.length)) (4 * y.a.cs.length)
      rw [hsi]
      have hx : y.a.xacc := hxacc
      unfold ShA.xacc at hx
      rw [hall] at hx
      have h2 := hx.sub (4 * lows.length) (4 * y.a.cs.length) (by simp only [List.length_append]; lia)
      have e2 : y.a.top - BitVec.ofNat 64 (4 * (lows ++ y.a.cs).length) + BitVec.ofNat 64 (4 * lows.length) = y.a.top - BitVec.ofNat 64 (4 * y.a.cs.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [List.length_append, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia
      rwa [e2] at h2
    · show WrOK (t.noMem.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ ConLecheX86.Hand.Kept.WkTab.WkAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact ⟨hta'.num.1, hta'.num.2.2⟩
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, rangeSC, rangeWC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun tp' => Entails.sepExists_elim fun kk' => Entails.sepExists_elim fun gen' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c48' => Entails.sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, htok', hts'⟩, _, hgr, hlen', hst', hout⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : wTGeom y.x.tv vi'.1 := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : instRevRangeWF2 memoNever y.σ.store y.a.e (y.a.cs.map BitVec.toNat).toArray 0 y.a.cs.length y.a.d =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hcx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := instRevRangeW_specF2 hso.wf hE hAD hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := hkk.1
    have hlive : ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
    obtain ⟨nk, hn1, hn2, hn2w, hn3⟩ := num_after (c' := c') (P := c'.num = nextNum c.num ∨ (en ≠ 2#32 ∧ c'.num = nextNum (nextNum c.num))) (Q := 240 ≤ (sizeMark y.x.img.us y.a.e).toNat ∧
        NInv (hsOf y.a.all) y.a.all.length y.a.all.length st' c'.num c'.wn ∧
        ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf y.a.all) y.a.all.length y.a.all.length st' c'.num c'.wk) hin (by
      rcases hout with h1 | h1 | ⟨h1, h2, h3, h4, h5⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · refine .inr (.inr ⟨h2, h3, ?_, ?_, ?_⟩)
        · rw [← hdi]; exact h1
        · have h4' : NInv (arrOf (lows ++ y.a.cs)) (lows ++ y.a.cs).length y.a.all.length st' c'.num c'.wn := h4
          rw [hall] at h4' ⊢; exact h4'
        · have h5' : ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (arrOf (lows ++ y.a.cs)) (lows ++ y.a.cs).length y.a.all.length st' c'.num c'.wk := h5
          rw [hall] at h5' ⊢; exact h5')
    have hts2 : ConLecheX86.F2.Prove.Kept.MemoTable.TblKeep g0 { vi'.2 with num := nk } := hts'
    have htok2 : ConLecheX86.F2.Prove.Kept.MemoTable.TblOK st' { vi'.2 with num := nk } := htok'
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c48' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem { vi'.2 with num := nk }), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right c' (Entails.sepExists_right y.φ ?_))))
    refine entails_trans ?_ (pure_intro ⟨⟨?_, ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hst', hk1.lrel, hk1.lbound, hk1.hbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hkk.2.mem htok2 hts2 hg0 }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts2 hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩, hn1, ?_⟩)
    · refine entails_trans ?_ (sepConj_mono_left (kset_shut (wmW M L) y.S y.B _ _ _ en))
      rw [kset_open M L y.S y.B _ c' en (show c'.wn = nk.1.wn from hn2.symm) (show c'.wk = nk.1.wk from hn2w.symm)]
      simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ShA.xcells, hall, lowCells_join,
        ConLecheX86.F2.Prove.Walk.Range.Cells,
        ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.Hand.Kept.WkTab.doorT, ConLecheX86.F2.Prove.Kept.MemoTable.imTD]
      rw [show keptOthersW M y.S (ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c48'
          (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem { vi'.2 with num := nk })) = keptOthersW M y.S y.x.kept from rfl,
        show ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S (KeptW.mem (ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c48'
          (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem { vi'.2 with num := nk }))) = ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem from
          ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts2 hg0,
        show ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD y.S (KeptW.mem (ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c48'
          (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem { vi'.2 with num := nk }))) = ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD y.S vi'.2 from rfl,
        show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
        show t.regs.rsi.toBitVec = y.a.top from hsi]
      simp only [walkW, walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT]
      xentU
    · show Red.instRevRangeF2 y.a.e y.a.args 0 y.a.cs.length y.a.d y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      exact ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun', rfl⟩
    · rcases hn3 with h1 | ⟨h1, h2, h3, h4, h5⟩
      · exact .inl h1
      · refine .inr ⟨h3, h1, h2, ?_, ?_⟩
        · show NInv _ _ _ _ _ nk.1.wn
          rw [hn2]; exact h4
        · show ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none _ _ _ _ _ nk.1.wk
          rw [hn2w]; exact h5
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

omit [XHost] in
/-- The next number is another one, from 1 to 65,535. -/
theorem nextNum_facts {N : Nat} (h : N < 2 ^ 16) : nextNum N ≠ N ∧ 1 ≤ nextNum N ∧ nextNum N < 2 ^ 16 := by
  unfold nextNum
  split <;> lia

omit [XHost] in
theorem nextNum2_facts {N : Nat} (h : N < 2 ^ 16) : nextNum (nextNum N) ≠ N ∧ 1 ≤ nextNum (nextNum N) ∧ nextNum (nextNum N) < 2 ^ 16 := by
  unfold nextNum
  split <;> split <;> lia

/-- `rangeNK` with the reservation, the entry store and the tables image fixed. -/
def fixN (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) :=
  { rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd with
    args := fun a t => (rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

def fixNE (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (en : BitVec 32) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) :=
  { fixN M L nd dd st0 vi0 g0 with
    pre := fun a t => KSetE (wmW M L) a.S a.B a.x ((wmW M L).gen a.x.kept) ((wmW M L).old a.x.kept) en ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim a.φ a.e ∗ ConLecheX86.Prove.F7.RangeA.xcells a.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) }

set_option maxHeartbeats 4000000 in
/-- **`inst_rev_range_c` on closed values, with what became of the numbered walk's table.** -/
theorem rangeNK_of_tab (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ en st0 i0 g dd lows, (rangeSC (ConLecheX86.Hand.Kept.WkTab.doorT (ConLecheX86.F2.Prove.Kept.MemoTable.imTD
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) en) dm dd lows en).Meets dd entry)
    (nd : Nat) (hnd : 64 ≤ nd) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2
  have hE : ∀ en, (fixNE M L nd (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.σ.store a.x.tv a.x.kept.mem en).Meets 0 entry := by
    intro en
    refine (tabK_of M L (nd := nd) [] a.σ.store a.x.tv a.x.kept.mem en hdm hnd
      (ConLecheX86.Compose.Bridge.meets_area (h en a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat) []))).refine ?_
    intro y t' _m _R hargs' hacc' _hm
    obtain ⟨⟨⟨h1, h2, h3, h4, -, h5, h6, h7⟩, hcl, h16, hd0, hcov⟩, hx⟩ := hargs'
    have hn : NumOK (numI y.x) := (KeptW.mem y.x.kept).num.2
    refine ⟨(⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a, []⟩⟩, numI y.x), SepProp.emp, ?_, ?_, hacc', fun s => ?_, fun _ _ => trivial, fun _ _ h => h⟩
    · rw [sepConj_emp]
      exact entails_refl _
    · exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hcov, ⟨hd0, fun v hv => (hcl v hv).2⟩, .inl ⟨rfl, rfl⟩, hx.1, rfl, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · rw [sepConj_emp]
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun c' =>
        Entails.sepExists_elim fun φ' => Entails.pure_left fun ⟨hq, ho, ht⟩ => ?_
      have hg : c'.num = (numI x').num := by
        rcases ht with ⟨h1, -, h3⟩ | ⟨-, -, h3, -⟩
        · exact h1.trans h3.symm
        · exact h3.symm
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (entails_trans ?_ (pure_intro ⟨hq, ?_, ?_⟩)))))
      · show _ ⊢ KCells _ _ _ _ ∗ _
        rw [ConLecheX86.F2.Prove.Head.kcells_gen (wmW M L), hg, ← ho]
        exact entails_refl _
      · rcases ht with ⟨h1, h2, h3⟩ | ⟨-, h2, h3, h4⟩
        · exact .inl ⟨congrArg numW h3, h2⟩
        · have h2 : c'.num = nextNum (numI y.x).num ∨ (en ≠ 2#32 ∧ c'.num = nextNum (nextNum (numI y.x).num)) := h2
          obtain ⟨n1, n2, n3⟩ : c'.num ≠ (numI y.x).num ∧ 1 ≤ c'.num ∧ c'.num < 2 ^ 16 := by
            rcases h2 with h2 | ⟨-, h2⟩
            · rw [h2]; exact nextNum_facts hn.num
            · rw [h2]; exact nextNum2_facts hn.num
          refine .inr ⟨?_, ?_, ?_⟩
          · show numW (numI x').num ≠ numW (numI y.x).num
            rw [h3]; exact fun e => n1 (numW_inj n3 hn.num e)
          · show numW (numI x').num ≠ 0#32
            rw [h3, ← numW_zero]; exact fun e => by have := numW_inj n3 (by decide) e; lia
          · show NInv _ _ _ _ (numOf (numW (numI x').num)) _ ∧ ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none _ _ _ _ (numOf (numW (numI x').num)) _
            rw [h3, numOf_numW n3]; exact h4
      · intro hs
        rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
        · exact ⟨congrArg numW h3, h2⟩
        · exact absurd h1 (Nat.not_le.mpr hs)
  have hF : (fixN M L nd (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.σ.store a.x.tv a.x.kept.mem).Meets 0 entry := by
    refine ConLecheX86.Hand.Kept.WkTab.meets_of_each hE (fun y t' _ _ => ?_) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ => entails_refl _) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    show KCells _ _ _ _ ∗ _ ⊢ ∃∗ en, KSetE _ _ _ _ _ _ en ∗ _
    rw [kcells_opener (wmW M L), sepConj_assoc]
    refine entails_trans (sepConj_mono_left (ConLecheX86.Hand.Kept.WkTab.bytes_word _)) ?_
    rw [sepExists_sepConj]
    refine Entails.sepExists_elim fun en => Entails.sepExists_right en (Entails.of_eq ?_)
    unfold KSetE
    dsimp only
    generalize KNoGen0 _ _ _ _ = K
    ac_rfl
  exact hF a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by lia, rfl, rfl, rfl⟩ hacc hstk

/-- `rangeShK` with the reservation, the array in front, the entry store and the tables image fixed. -/
def fixS (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (lows : List (BitVec 32)) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA) :=
  { rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd with
    args := fun a t => (rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.a.lows = lows ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
/-- **`inst_rev_range_c` with the number set back by one.** -/
theorem rangeShK_of_tab (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ en st0 i0 g dd lows, (rangeSC (ConLecheX86.Hand.Kept.WkTab.doorT (ConLecheX86.F2.Prove.Kept.MemoTable.imTD
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) en) dm dd lows en).Meets dd entry)
    (nd : Nat) (hnd : 64 ≤ nd) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
  have hT := tabK_of M L (nd := nd) a.a.lows a.σ.store a.x.tv a.x.kept.mem 2#32 hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (h 2#32 a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.a.lows))
  have hF : (fixS M L nd (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.a.lows a.σ.store a.x.tv a.x.kept.mem).Meets 0 entry := by
    refine hT.refine ?_
    intro y t' _m _R hargs' hacc' _hm
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, hd0, hg0, h240, hcl, h16, htop, htab, hcov⟩, hx⟩ := hargs'
    have hn : NumOK (numI y.x) := (KeptW.mem y.x.kept).num.2
    have hn1 : 1 ≤ (numI y.x).num := Nat.pos_of_ne_zero fun e => hg0 (by show numW (numI y.x).num = 0#32; rw [e]; exact numW_zero)
    have htab' : NInv (hsOf y.a.all) y.a.all.length y.a.all.length y.σ.store (numI y.x).num (numI y.x).wn ∧
        ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf y.a.all) y.a.all.length y.a.all.length y.σ.store (numI y.x).num (numI y.x).wk := by
      have h : NInv (hsOf y.a.all) y.a.all.length y.a.all.length y.σ.store (numOf (numW (numI y.x).num)) (numI y.x).wn ∧
        ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf y.a.all) y.a.all.length y.a.all.length y.σ.store (numOf (numW (numI y.x).num)) (numI y.x).wk := htab
      rwa [numOf_numW hn.num] at h
    refine ⟨(y, { numI y.x with num := (numI y.x).num - 1, old := 0 }), SepProp.emp, ?_, ?_, hacc', fun s => ?_, fun _ _ => trivial, fun _ _ h => h⟩
    · rw [sepConj_emp]
      show KSetE _ _ _ _ (numW (numI y.x).num - 65536#32) 0#32 2#32 ∗ _ ⊢ KSetE _ _ _ _ (numW ((numI y.x).num - 1)) (numW 0) 2#32 ∗ _
      rw [numW_pred hn1 hn.num, numW_zero]
      exact entails_refl _
    · exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hcov, ⟨hd0, fun v hv => (hcl v (List.mem_append_right _ hv)).2⟩, .inr ⟨rfl, hn1, fun v hv => (hcl v hv).1, h16, htop, htab'⟩, hx⟩
    · rw [sepConj_emp]
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun c' =>
        Entails.sepExists_elim fun φ' => Entails.pure_left fun ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, ho, ht⟩ => ?_
      have hN : (numI x').num = (numI y.x).num ∧ NInv (hsOf y.a.all) y.a.all.length y.a.all.length σ'.store (numI y.x).num (numI x').wn ∧
          ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none (hsOf y.a.all) y.a.all.length y.a.all.length σ'.store (numI y.x).num (numI x').wk := by
        rcases ht with ⟨-, u2, u3⟩ | ⟨-, u2, u3, u4⟩
        · obtain ⟨E, -⟩ := Option.isSome_iff_exists.mp h3.2.2.2.2.2.1
          refine ⟨u3, ?_⟩
          rw [(Prod.mk.inj u2).1, (Prod.mk.inj u2).2]
          exact ⟨htab'.1.ext (by simp [hsOf]) h4.1.wf (argsDecW (st := y.σ.store) y.a.all E fun v hv => (hcl v hv).1) q3.1.wf q5,
            ConLecheX86.F2.Prove.Walk.Wn.WkInv.ext_none (by simp [hsOf]) htab'.2 h4.1.wf (argsDecW (st := y.σ.store) y.a.all E fun v hv => (hcl v hv).1) q3.1.wf q5⟩
        · have e : c'.num = (numI y.x).num := by
            rw [u2.resolve_right fun h => h.1 rfl]
            show nextNum ((numI y.x).num - 1) = _
            have := hn.num
            unfold nextNum
            rw [ite_eq_left (by lia)]; lia
          exact ⟨u3.trans e, e ▸ u4⟩
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right (numW c'.num) (Entails.sepExists_right φ'
        (entails_trans ?_ (pure_intro ⟨q1, q2, q3, q4, q5, q6, q7, congrArg numW hN.1, ?_⟩))))))
      · show _ ⊢ KSet _ _ _ _ _ (numW (numI x').old) ∗ _
        rw [ho]
        exact entails_refl _
      · show NInv _ _ _ _ (numOf (numW (numI x').num)) _ ∧ ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none _ _ _ _ (numOf (numW (numI x').num)) _
        rw [hN.1, numOf_numW hn.num]; exact hN.2
  exact hF a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by lia, rfl, rfl, rfl, rfl⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.RangeTabK
