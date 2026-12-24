import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Offset
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

section TextFacts2

open ConLecheX86.Link

/-- `testl $2048, 0(%r15,%rdi,4)`: bit 11 of the header unit. -/
theorem big_iffU (c : BitVec 32) : (c &&& 2048#32 = 0#32) ↔ fld (c.setWidth 64) 11 1 = 0 := by
  have := big_iff (c.setWidth 64)
  rwa [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at this

/-- `isNatZero` as the text tests it: the pinned handle, or the small literal 0 (F_BIGNAT clear, word 1 zero). -/
theorem nz_iff {st : Store} {us : List (BitVec 32)} {fe : EnvV} (hwf : st.WF) (har : ArenaOK2 st us)
    (hp : PayloadOK2 st us) {z a : Nat} (hz : PinnedConst st fe .natZeroName z) {v : NodeE}
    (hv : st.viewE? a = some v) :
    nzV fe st v = true ↔
      (a = z ∨ (tagOf (.e v) = 9 ∧ fld (hdrAt us a) 11 1 = 0 ∧ (u64At us (a + 2)).toNat = 0)) := by
  obtain ⟨n0, hzv, hn0⟩ := hz
  have hnb := hp.natBit2 a (.e v) (node?_of_viewE hv)
  have hf := fields_of_viewE har hv
  have hl := fld1_lt (hdrAt us a)
  constructor
  · intro h
    rcases v with _ | _ | _ | ⟨c, us'⟩ | _ | _ | _ | _ | m | _ | _
    all_goals (try (simp only [nzV] at h; exact absurd h (by decide)))
    · left
      simp only [nzV, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hc : c = fe.wk.get .natZeroName := beq_iff_eq.mp (h2 : (c == fe.wk.get .natZeroName) = true)
      have hus : us' = n0 := viewLs_inj hwf (beq_iff_eq.mp h1) hn0
      subst hc hus
      exact viewE_inj hwf hv hzv
    · rcases m with _ | m
      · right
        have hnb' : (fld (hdrAt us a) 11 1 = 1) = (2 ^ 64 ≤ 0) := hnb
        have hf' : 0 < 2 ^ 64 → u64At us (a + 2) = BitVec.ofNat 64 0 := hf
        refine ⟨rfl, ?_, ?_⟩
        · have : ¬ fld (hdrAt us a) 11 1 = 1 := fun h' => by rw [hnb'] at h'; lia
          lia
        · rw [hf' (by decide)]; rfl
      · simp only [nzV] at h; exact absurd h (by decide)
  · rintro (rfl | ⟨ht, hb, hw⟩)
    · rw [hzv] at hv
      cases hv
      have e1 : (st.viewLs? n0 == some []) = true := by rw [hn0]; rfl
      have e2 : wkIs fe (fe.wk.get .natZeroName) .natZeroName = true := beq_self_eq_true _
      simp only [nzV, e1, e2]; rfl
    · obtain ⟨m, rfl⟩ := tag_natLit hv ht
      have hnb' : (fld (hdrAt us a) 11 1 = 1) = (2 ^ 64 ≤ m) := hnb
      have hf' : m < 2 ^ 64 → u64At us (a + 2) = BitVec.ofNat 64 m := hf
      have hm : ¬ 2 ^ 64 ≤ m := fun h' => by rw [← hnb'] at h'; lia
      have := hf' (by lia)
      rw [this, BitVec.toNat_ofNat] at hw
      have : m = 0 := by lia
      subst this; rfl

/-- A literal the text hands to `nat_pred`: F_BIGNAT set, or word 1 nonzero. -/
theorem lit_pos {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) (hp : PayloadOK2 st us) {a : Nat}
    {v : NodeE} (hv : st.viewE? a = some v) (ht : tagOf (.e v) = 9)
    (h : fld (hdrAt us a) 11 1 ≠ 0 ∨ (u64At us (a + 2)).toNat ≠ 0) : ∃ m, v = .natLit (m + 1) := by
  obtain ⟨m, rfl⟩ := tag_natLit hv ht
  have hnb : (fld (hdrAt us a) 11 1 = 1) = (2 ^ 64 ≤ m) := hp.natBit2 a _ (node?_of_viewE hv)
  have hf : m < 2 ^ 64 → u64At us (a + 2) = BitVec.ofNat 64 m := fields_of_viewE har hv
  have hl := fld1_lt (hdrAt us a)
  rcases m with _ | m
  · exfalso
    have : ¬ fld (hdrAt us a) 11 1 = 1 := fun h' => by rw [hnb] at h'; lia
    rw [hf (by decide)] at h
    rcases h with h | h
    · lia
    · exact h rfl
  · exact ⟨m, rfl⟩

/-- A literal the text answers `none` for without a call: F_BIGNAT clear, word 1 zero. -/
theorem lit_zero {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) (hp : PayloadOK2 st us) {a : Nat}
    {v : NodeE} (hv : st.viewE? a = some v) (ht : tagOf (.e v) = 9) (hb : fld (hdrAt us a) 11 1 = 0)
    (hw : (u64At us (a + 2)).toNat = 0) : v = .natLit 0 := by
  obtain ⟨m, rfl⟩ := tag_natLit hv ht
  have hnb : (fld (hdrAt us a) 11 1 = 1) = (2 ^ 64 ≤ m) := hp.natBit2 a _ (node?_of_viewE hv)
  have hf : m < 2 ^ 64 → u64At us (a + 2) = BitVec.ofNat 64 m := fields_of_viewE har hv
  have hm : ¬ 2 ^ 64 ≤ m := fun h' => by rw [← hnb] at h'; lia
  rw [hf (by lia), BitVec.toNat_ofNat] at hw
  have : m = 0 := by lia
  rw [this]

theorem nz_and_false {st : Store} {us : List (BitVec 32)} {fe : EnvV} (hwf : st.WF) (har : ArenaOK2 st us)
    (hp : PayloadOK2 st us) {z a b : Nat} (hz : PinnedConst st fe .natZeroName z) {va vb : NodeE}
    (hva : st.viewE? a = some va) (hvb : st.viewE? b = some vb)
    (h : ¬ (a = z ∨ (tagOf (.e va) = 9 ∧ fld (hdrAt us a) 11 1 = 0 ∧ (u64At us (a + 2)).toNat = 0)) ∨
      ¬ (b = z ∨ (tagOf (.e vb) = 9 ∧ fld (hdrAt us b) 11 1 = 0 ∧ (u64At us (b + 2)).toNat = 0))) :
    (nzV fe st va && nzV fe st vb) = false := by
  rcases h with h | h
  · have e : nzV fe st va = false := by
      cases hc : nzV fe st va
      · rfl
      · exact absurd ((nz_iff hwf har hp hz hva).mp hc) h
    rw [e]; rfl
  · have e : nzV fe st vb = false := by
      cases hc : nzV fe st vb
      · rfl
      · exact absurd ((nz_iff hwf har hp hz hvb).mp hc) h
    rw [e, Bool.and_false]

/-- A natural literal spans at least six units (`Node.units`: not a 12-byte node), so its word 1 (units
`h + 2`, `h + 3`) is inside the arena. -/
theorem natLit_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : tagOf (.e v) ≠ 9 ∨ h + 4 ≤ img.us.length := by
  obtain ⟨-, -, -, hsp, -⟩ := live_facts2 hok hv
  by_cases ht : tagOf (.e v) = 9
  · obtain ⟨m, rfl⟩ := tag_natLit hv ht
    right
    have hu : (Node.e (.natLit m)).units = 2 * (Node.e (.natLit m)).words := units_big rfl
    have hw : 3 ≤ (Node.e (.natLit m)).words := by simp only [Node.words]; split <;> lia
    lia
  · left; exact ht

/-- A unit compared with a pinned slot: `cmpl 8476(%r14), %eax` on a child handle below `2^32`. -/
theorem ofNat32_eq {f : Nat} (hf : f < 2 ^ 32) (c : BitVec 32) : BitVec.ofNat 32 f = c ↔ f = c.toNat := by
  constructor
  · intro h; rw [← h, BitVec.toNat_ofNat]; lia
  · intro h; rw [h]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt c.isLt

/-- A plain side (an application whose function is not `g`, or a node that is neither an application nor a
natural literal, at a handle other than `z`) is not `isNatZero`. -/
theorem plain_nz {st : Store} {us : List (BitVec 32)} {fe : EnvV} (hwf : st.WF) (har : ArenaOK2 st us)
    (hp : PayloadOK2 st us) {z g a : Nat} (hz : PinnedConst st fe .natZeroName z) {v : NodeE}
    (hv : st.viewE? a = some v)
    (h : (∃ f y, v = .app f y ∧ f ≠ g) ∨ (tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 9 ∧ a ≠ z)) :
    nzV fe st v = false := by
  rcases h with ⟨f, y, rfl, -⟩ | ⟨-, h9, hne⟩
  · rfl
  · cases hc : nzV fe st v
    · rfl
    · rcases (nz_iff hwf har hp hz hv).mp hc with h | ⟨h, -⟩
      · exact absurd h hne
      · exact absurd h h9

/-- `natPred?` of a plain side is `none`, the state unchanged. -/
theorem plain_np {σ : RState} {fe : EnvV} (hwf : σ.store.WF) {z g a : Nat}
    (hg : PinnedConst σ.store fe .natSuccName g) {v : NodeE} (hv : σ.store.viewE? a = some v)
    (h : (∃ f y, v = .app f y ∧ f ≠ g) ∨ (tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 9 ∧ a ≠ z)) :
    natPredH?MkF2 fe a σ = .ok (none, σ) := by
  rcases h with ⟨f, y, rfl, hne⟩ | ⟨h5, h9, -⟩
  · exact np_notsucc hwf hv hg hne
  · exact np_other hv h9 h5

/-- **Two plain sides: `defeqOffsetH` answers `none` with the state unchanged.** -/
theorem off_plain {k : KnotH} {fe : EnvV} {d : Nat} {σ : RState} {us : List (BitVec 32)}
    (hwf : σ.store.WF) (har : ArenaOK2 σ.store us) (hp : PayloadOK2 σ.store us) {z g a b : Nat}
    (hz : PinnedConst σ.store fe .natZeroName z) (hg : PinnedConst σ.store fe .natSuccName g)
    {va vb : NodeE} (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb)
    (hpa : (∃ f y, va = .app f y ∧ f ≠ g) ∨ (tagOf (.e va) ≠ 5 ∧ tagOf (.e va) ≠ 9 ∧ a ≠ z))
    (hpb : (∃ f y, vb = .app f y ∧ f ≠ g) ∨ (tagOf (.e vb) ≠ 5 ∧ tagOf (.e vb) ≠ 9 ∧ b ≠ z)) :
    defeqOffsetHF2 k fe d a b σ = .ok (none, σ) := by
  have hn : (nzV fe σ.store va && nzV fe σ.store vb) = false := by
    rw [plain_nz hwf har hp hz ha hpa]; rfl
  rw [off_lits ha hb hn]
  cases hl : (litV va && litV vb)
  · rw [offT1_pred ha hb hl, offT2_run (plain_np hwf hg ha hpa), offT3_run (plain_np hwf hg hb hpb), offT4_nl]
  · rw [Bool.and_eq_true] at hl
    exact offT1_none ha hb hl.1 hl.2

end TextFacts2

section Region2

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem pmem_entry {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (h24 : 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
        (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
          (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
            s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
              (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us ∗
                      (s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.x.img.top ∗
                        (s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.x.img.limit ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.x.img.limit - 3)) ∗
                          HotCellsApp2 s.regs.r14.toBitVec x.x.img.tapp ∗
                            HotCellsLam2 s.regs.r14.toBitVec x.x.img.tlam ∗
                              HotCellsPi2 s.regs.r14.toBitVec x.x.img.tpi) ∗
                    V.T.cells s.regs.r14.toBitVec x.x.tv ∗
                      V.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env ∗
                        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.x.hs ∗
                          V.keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.kept) ∗
                  ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
                      FuelCell s.regs.r14.toBitVec x.φ ∗ TowerCell s.regs.r14.toBitVec x.e) ∗
                    memRegion x.lo (s.regs.rsp.toBitVec.toNat - 24 - x.lo.toNat)) ∗
                R)) :
    m ⊨ PMem V x R ra t x.x x.φ (s.regs.rsp.toBitVec - 24#64) := by
  simp only [PMem]
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, e8, e16, e24, hr]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hS : HSlots V)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, hrH, -⟩ := id hka
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := span_of_viewE hrep.1 hva
  have hspb := span_of_viewE hrep.1 hvb
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by lia))
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hhl, hz70, hs71⟩ := hS x.fe x.σ.store x.x.img x.x.hs hrep.1 hrep.2.2.2.1
  have hr70 : X86WP.RdOK (s.regs.r14.toBitVec + 8472#64) 4 := by
    have e : x.S + 8472#64 = x.S + 8192#64 + BitVec.ofNat 64 280 := by rw [BitVec.add_assoc]; rfl
    rw [h14, e]; exact hrH.sub 280 4 (by lia)
  have hr71 : X86WP.RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have e : x.S + 8476#64 = x.S + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
    rw [h14, e]; exact hrH.sub 284 4 (by lia)
  have htA := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hva
  have htB := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvb
  have htA' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e va)) := hdi ▸ htA
  have htB' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
  have hca := hcmp hdi hspa.2.2.2
  have hcb := hcmp hsi hspb.2.2.2
  have hja : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hjb : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hp : PayloadOK2 x.σ.store x.x.img.us := V.payload hrep.2.1
  have hrsp' : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]
  have hrr : X86WP.RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; lia)).1
    simpa using this
  have hmem' : ∀ m', (m' ⊨ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us ∗
              (s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.x.img.top ∗
                (s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.x.img.limit ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.x.img.limit - 3)) ∗
                  HotCellsApp2 s.regs.r14.toBitVec x.x.img.tapp ∗
                    HotCellsLam2 s.regs.r14.toBitVec x.x.img.tlam ∗
                      HotCellsPi2 s.regs.r14.toBitVec x.x.img.tpi) ∗
            V.T.cells s.regs.r14.toBitVec x.x.tv ∗
              V.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env ∗
                ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.x.hs ∗
                  V.keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.kept) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
              FuelCell s.regs.r14.toBitVec x.φ ∗ TowerCell s.regs.r14.toBitVec x.e) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) →
      m' ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
        emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m' h
    simp only [KCells, KnotWords, LimitCell, StoreCells2, emp_sepConj]
    rw [← h14, ← h15]; rw [hsp] at h; exact h
  simp only [KnotWords, LimitCell, StoreCells2] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  have hid := fun (_ : Unit) => (⟨hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn, hφt,
    hlo, hneed, hka, hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hwB', hsl, hz70, hs71, htA, htB, hca, hcb,
    hwf, hwf2, har, hp, hrsp', hmem'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hS hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hla hlb hrep hφn hφt hlo hneed hka hxacc harea hwS hwB
    hrH hva hvb hspa hspb hwB' hsl hz70 hs71 htA htB hca hcb hwf hwf2 har hp hrsp' hmem'
  xrun hk
  all_goals (refine match hid () with
    | ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn, hφt, hlo, hneed, hka, hxacc,
      harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hwB', hsl, hz70, hs71, htA, htB, hca, hcb, hwf, hwf2, har, hp,
      hrsp', hmem'⟩ => ?_; clear hid)
  all_goals try (
    xend
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (by rw [← sepConj_assoc] at hm; exact hm))
  all_goals try (simp only [htA', htB', hca, hcb, beq_eq_false_iff_ne, ne_eq,
    ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32),
    ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 5 < 32)] at *)
  all_goals try (
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at *; assumption
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, hneed⟩,
        ⟨hka, hxacc, harea⟩, hal, hge⟩
    · simp only [KnotWords, LimitCell, StoreCells2]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
    all_goals decide)
  all_goals (
    xend
    refine rmC_ret_same none hrsp' hdf hsaved hkept
      (off_plain (z := (x.x.hs.getD 70 0#32).toNat) (g := (x.x.hs.getD 71 0#32).toNat) hwf har hp hz70 hs71
        hva hvb ?_ ?_) rfl hrep (hmem' m hm)
    · first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := tag_app (v := va) (by lia)
           subst hfy
           have hfw : x.x.img.us.getD (x.a.a + 1) 0#32 = BitVec.ofNat 32 f ∧
               x.x.img.us.getD (x.a.a + 2) 0#32 = BitVec.ofNat 32 y := fields_of_viewE har hva
           obtain ⟨⟨vf, hvf⟩, -⟩ := app_live hwf hva
           have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
           have hne : ¬ x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = x.x.hs.getD 71 0#32 := by
             assumption
           rw [hdi, hfw.1, ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩)
    · first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := tag_app (v := vb) (by lia)
           subst hfy
           have hfw : x.x.img.us.getD (x.a.b + 1) 0#32 = BitVec.ofNat 32 f ∧
               x.x.img.us.getD (x.a.b + 2) 0#32 = BitVec.ofNat 32 y := fields_of_viewE har hvb
           obtain ⟨⟨vf, hvf⟩, -⟩ := app_live hwf hvb
           have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
           have hne : ¬ x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 = x.x.hs.getD 71 0#32 := by
             assumption
           rw [hsi, hfw.1, ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hS : HSlots V)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal, hge⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, hrH, -⟩ := id hka
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := span_of_viewE hrep.1 hva
  have hspb := span_of_viewE hrep.1 hvb
  have hna := natLit_span hrep.1 hva
  have hnb := natLit_span hrep.1 hvb
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by lia))
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hhl, hz70, hs71⟩ := hS x.fe x.σ.store x.x.img x.x.hs hrep.1 hrep.2.2.2.1
  have hr70 : X86WP.RdOK (s.regs.r14.toBitVec + 8472#64) 4 := by
    have e : x.S + 8472#64 = x.S + 8192#64 + BitVec.ofNat 64 280 := by rw [BitVec.add_assoc]; rfl
    rw [h14, e]; exact hrH.sub 280 4 (by lia)
  have htA := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hva
  have htB := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvb
  have htA' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e va)) := hdi ▸ htA
  have htB' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
  have hca := hcmp hdi hspa.2.2.2
  have hcb := hcmp hsi hspb.2.2.2
  have hja : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hjb : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  simp only [KnotWords, LimitCell, StoreCells2, memRegion_zero, emp_sepConj] at hmem ⊢
  rw [← h14, ← h15, ← hsp] at hmem ⊢
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hwf := hrep.1.wf
  have har := hrep.1.arena
  have hp : PayloadOK2 x.σ.store x.x.img.us := V.payload hrep.2.1
  have hal8 : s.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  rw [memRegion_split_below (n := 24) h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hid := fun (_ : Unit) => (⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn,
    hφt, hlo, hneed, hka, hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA,
    htB, hca, hcb, hwf, har, hp, hal8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hS hmem hsp hsaved hdf hkept hal hge h14 h15 hdi hsi hdx hla hlb hrep hφn hφt hlo hneed hka hxacc harea hwS
    hwB hrH hva hvb hspa hspb hna hnb hwB' hsl hz70 hs71 htA htB hca hcb hwf har hp hal8
  xrun hk
  all_goals (refine match hid () with
    | ⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn, hφt, hlo, hneed, hka, hxacc,
      harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA, htB, hca, hcb, hwf, har, hp,
      hal8⟩ => ?_; clear hid)
  all_goals try (simp only [htA', htB', ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32)] at *)
  all_goals try (
    have hja3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := (by lia)
    have hid := fun (_ : Unit) => (⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn,
      hφt, hlo, hneed, hka, hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA,
      htB, hca, hcb, hwf, har, hp, hal8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hsp hsaved hdf hkept hal hge h14 h15 hdi hsi hdx hla hlb hrep hφn hφt hlo hneed hka hxacc harea hwS hwB
      hrH hva hvb hspa hspb hna hnb hwB' hsl hz70 hs71 htA htB hca hcb hwf har hp hal8
    xrun hk
    all_goals (refine match hid () with
      | ⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn, hφt, hlo, hneed, hka,
        hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA, htB, hca, hcb, hwf,
        har, hp, hal8⟩ => ?_; clear hid))
  all_goals try (
    have htB2 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
    simp only [htB2, ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32), beq_eq_false_iff_ne,
      ne_eq, bv0] at *)
  all_goals try (
    have hjb3 : s.regs.rsi.toBitVec.toNat + 3 < x.x.img.us.length := (by lia)
    have hid := fun (_ : Unit) => (⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn,
      hφt, hlo, hneed, hka, hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA,
      htB, hca, hcb, hwf, har, hp, hal8, htB2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hsp hsaved hdf hkept hal hge h14 h15 hdi hsi hdx hla hlb hrep hφn hφt hlo hneed hka hxacc harea hwS hwB
      hrH hva hvb hspa hspb hna hnb hwB' hsl hz70 hs71 htA htB hca hcb hwf har hp hal8 htB2
    xrun hk
    all_goals (refine match hid () with
      | ⟨hsp, hsaved, hdf, hkept, hal, hge, h14, h15, hdi, hsi, hdx, hla, hlb, hrep, hφn, hφt, hlo, hneed, hka,
        hxacc, harea, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hnb, hwB', hsl, hz70, hs71, htA, htB, hca, hcb, hwf,
        har, hp, hal8, htB2⟩ => ?_; clear hid))
  all_goals (try (
    have hA1 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e va)) := hdi ▸ htA
    have hB1 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
    have hbA1 : (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32) ↔
        fld (hdrAt x.x.img.us x.a.a) 11 1 = 0 := by rw [hdi]; exact big_iffU _
    have hbB1 : (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32) ↔
        fld (hdrAt x.x.img.us x.a.b) 11 1 = 0 := by rw [hsi]; exact big_iffU _
    have hwA1 : u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2) = u64At x.x.img.us (x.a.a + 2) := by rw [hdi]
    have hwB1 : u64At x.x.img.us (s.regs.rsi.toBitVec.toNat + 2) = u64At x.x.img.us (x.a.b + 2) := by rw [hsi]
    simp only [hA1, hB1, hca, hcb, hbA1, hbB1, hwA1, hwB1, bv0, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32)] at *))
  all_goals try (
    xcut (.out (some true) x.σ x.x x.φ)
    · exact ⟨pregs_entry V hsp hsaved hdf hkept hal8 hge hlo h14 h15 hsi hdx hφn hφt hka harea hla hlb hrep
            rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩,
          rfl, off_true hva hvb ((nz_iff (z := (x.x.hs.getD 70 0#32).toNat) hwf har hp hz70 hva).mpr (by lia))
            ((nz_iff (z := (x.x.hs.getD 70 0#32).toNat) hwf har hp hz70 hvb).mpr (by lia))⟩
    · exact pmem_entry V hsaved h14 h15 (by lia) hm
    all_goals decide)
  all_goals (
    xcut .lits
    · exact ⟨pregs_entry V hsp hsaved hdf hkept hal8 hge hlo h14 h15 hsi hdx hφn hφt hka harea hla hlb hrep
            rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, hdi,
          off_lits hva hvb (nz_and_false (z := (x.x.hs.getD 70 0#32).toNat) hwf har hp hz70 hva hvb (by lia))⟩
    · exact pmem_entry V hsaved h14 h15 (by lia) hm
    all_goals decide)

set_option maxHeartbeats 4000000 in
theorem r_lits {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hS : HSlots V) {nd : Nat}
    (hnd : nd + 32 ≤ cStackSlack) (hnp : (natPredC V nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) .lits := by
  xenter hk
  obtain ⟨hP, h12, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hsp24, -, -, -, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka, harea, hla, hlb, hrep⟩ := hP0
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, hrH, -⟩ := id hka
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := span_of_viewE hrep.1 hva
  have hspb := span_of_viewE hrep.1 hvb
  have hna := natLit_span hrep.1 hva
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hhl, hz70, hs71⟩ := hS x.fe x.σ.store x.x.img x.x.hs hrep.1 hrep.2.2.2.1
  have hr71 : X86WP.RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have e : x.S + 8476#64 = x.S + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
    rw [h14, e]; exact hrH.sub 284 4 (by lia)
  have htA := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hva
  have htB := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvb
  have hja : s.regs.r12.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hjb : s.regs.rbx.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hp : PayloadOK2 x.σ.store x.x.img.us := V.payload hrep.2.1
  have h14e := hP.2.2.1
  have h15e := hP.2.2.2.1
  have hr24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [PMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  have hid := fun (_ : Unit) => (⟨hnd, hnp, hP, h12, hM, hsp24, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn,
    hφt, hka, harea, hla, hlb, hrep, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hwB', hsl, hz70, hs71, htA, htB, hwf,
    hwf2, har, hp, h14e, h15e, hr24⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hS hnd hnp hmem hP h12 hM hsp24 hdf hkept hal hge hlo h14 h15 hbx hbp hφn hφt hka harea hla hlb hrep hwS hwB
    hrH hva hvb hspa hspb hna hwB' hsl hz70 hs71 htA htB hwf hwf2 har hp h14e h15e hr24
  xrun hk
  all_goals (refine match hid () with
    | ⟨hnd, hnp, hP, h12, hM, hsp24, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka, harea, hla, hlb,
      hrep, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hwB', hsl, hz70, hs71, htA, htB, hwf, hwf2, har, hp, h14e,
      h15e, hr24⟩ => ?_; clear hid)
  all_goals try (
    have hA1 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e va)) := h12 ▸ htA
    simp only [hA1, ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32)] at *)
  all_goals try (
    have hja3 : s.regs.r12.toBitVec.toNat + 3 < x.x.img.us.length := (by lia)
    have hid := fun (_ : Unit) => (⟨hnd, hnp, hP, h12, hM, hsp24, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp,
      hφn, hφt, hka, harea, hla, hlb, hrep, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hwB', hsl, hz70, hs71, htA,
      htB, hwf, hwf2, har, hp, h14e, h15e, hr24, hA1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _)
    clear hnd hnp hP h12 hM hsp24 hdf hkept hal hge hlo h14 h15 hbx hbp hφn hφt hka harea hla hlb hrep hwS hwB hrH
      hva hvb hspa hspb hna hwB' hsl hz70 hs71 htA htB hwf hwf2 har hp h14e h15e hr24 hA1
    xrun hk
    all_goals (refine match hid () with
      | ⟨hnd, hnp, hP, h12, hM, hsp24, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka, harea, hla,
        hlb, hrep, hwS, hwB, hrH, hva, hvb, hspa, hspb, hna, hwB', hsl, hz70, hs71, htA, htB, hwf, hwf2, har, hp,
        h14e, h15e, hr24, hA1⟩ => ?_; clear hid))
  all_goals (try (
    have hA1 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e va)) := h12 ▸ htA
    have hB1 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e vb)) := hbx ▸ htB
    have hbA1 : (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32 &&& 2048#32 = 0#32) ↔
        fld (hdrAt x.x.img.us x.a.a) 11 1 = 0 := by rw [h12]; exact big_iffU _
    have hwA1 : u64At x.x.img.us (s.regs.r12.toBitVec.toNat + 2) = u64At x.x.img.us (x.a.a + 2) := by rw [h12]
    simp only [hA1, hB1, hbA1, hwA1, bv0, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 10 < 32),
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 5 < 32)] at *))
  all_goals try (exfalso; lia)
  all_goals try (
    xcut (.out none x.σ x.x x.φ)
    · exact ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, rfl,
        hM.trans (offT1_none hva hvb ((lit_iff va).mpr (by lia)) ((lit_iff vb).mpr (by lia)))⟩
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    obtain ⟨f, y, hfy⟩ := tag_app (v := va) (by lia)
    subst hfy
    have hfw : x.x.img.us.getD (x.a.a + 1) 0#32 = BitVec.ofNat 32 f ∧
        x.x.img.us.getD (x.a.a + 2) 0#32 = BitVec.ofNat 32 y := fields_of_viewE har hva
    obtain ⟨⟨vf, hvf⟩, ⟨vy, hvy⟩⟩ := app_live hwf hva
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
    have hy32 : y < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvy)
    have hlo32 : x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = x.x.hs.getD 71 0#32 := by assumption
    rw [h12, hfw.1, ofNat32_eq hf32] at hlo32
    xcut (.predb (some y) x.σ x.x x.φ)
    · refine ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, ?_, fun _ e => by cases e; exact live_of hvy,
        hM.trans ((offT1_pred hva hvb (lit_and_false (by lia))).trans
          (offT2_run (np_succ hva (by rw [hlo32]; exact hs71))))⟩
      show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32)).toNat = y
      rw [h12]; exact unit_val hfw.2 hy32
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    obtain ⟨f, y, hfy⟩ := tag_app (v := va) (by lia)
    subst hfy
    have hfw : x.x.img.us.getD (x.a.a + 1) 0#32 = BitVec.ofNat 32 f ∧
        x.x.img.us.getD (x.a.a + 2) 0#32 = BitVec.ofNat 32 y := fields_of_viewE har hva
    obtain ⟨⟨vf, hvf⟩, ⟨vy, hvy⟩⟩ := app_live hwf hva
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
    have hlo32 : ¬ x.x.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = x.x.hs.getD 71 0#32 := by assumption
    rw [h12, hfw.1, ofNat32_eq hf32] at hlo32
    xcut (.predb none x.σ x.x x.φ)
    · refine ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, ?_, (by intro _ e; cases e),
        hM.trans ((offT1_pred hva hvb (lit_and_false (by lia))).trans
          (offT2_run (np_notsucc hwf hva hs71 hlo32)))⟩
      first | rfl | simp
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    have hz0 := lit_zero har hp hva (by lia) (by lia) (by lia)
    xcut (.predb none x.σ x.x x.φ)
    · refine ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, ?_, (by intro _ e; cases e),
        hM.trans ((offT1_pred hva hvb (lit_and_false (by lia))).trans
          (offT2_run (np_zero (by rw [← hz0]; exact hva))))⟩
      first | rfl | simp
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    xcut (.predb none x.σ x.x x.φ)
    · refine ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, ?_, (by intro _ e; cases e),
        hM.trans ((offT1_pred hva hvb (lit_and_false (by lia))).trans
          (offT2_run (np_other hva (by lia) (by lia))))⟩
      first | rfl | simp
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals (
    obtain ⟨mm, hvm⟩ := lit_pos har hp hva (by lia) (by lia)
    refine wpS_callK V (by xtgt) hnp ⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨x.a.a⟩⟩
      (F := ((s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec)) ∗ R)
      ?_ h14 h15 ?_ hrep hφt hφt hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    · simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
      rw [← h14, ← h15]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨h12, mm, by rw [← hvm]; exact hva⟩
    · show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp24, hr24]; lia
    · rw [hsp24, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp24, hr24]; lia
    · intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hc1, hl1⟩ := resOH_code hres1
      simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
      xrun hk
      xcut (.predb v1 σ1 x1 φ1)
      · exact ⟨pregs_step V hP rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrep1, hgeo1, hext1, hφ1, hext1_pk⟩, hc1, hl1,
          hM.trans ((offT1_pred hva hvb (lit_and_false (by lia))).trans (offT2_run hq1))⟩
      · simp only [PMem]; xsep hm
      all_goals decide
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14e h15e hkept (any_absorb hm'))))

set_option maxHeartbeats 4000000 in
theorem r_predb {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hS : HSlots V) {nd : Nat}
    (hnd : nd + 32 ≤ cStackSlack) (hnp : (natPredC V nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (pa : Option Handle) (σ : RState) (y : KImg V)
    (φ : Nat) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) (.predb pa σ y φ) := by
  xenter hk
  obtain ⟨hP, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, h12, hlpa, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hsp24, -, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka0, harea, -, hlb0, -⟩ :=
    hP0
  have hka := hka0.of_geom hgeo
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, hrH, -⟩ := id hka
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp (hlb0.ext hext)
  have hspb := span_of_viewE hrepY.1 hvb
  have hnb := natLit_span hrepY.1 hvb
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := h15 ▸ hwB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := hwB'
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hhl, -, hs71⟩ := hS x.fe σ.store y.img y.hs hrepY.1 hrepY.2.2.2.1
  have hr71 : X86WP.RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have e : x.S + 8476#64 = x.S + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
    rw [h14, e]; exact hrH.sub 284 4 (by lia)
  have htB := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrepY.1.arena hvb
  have hjb : s.regs.rbx.toBitVec.toNat + 2 < y.img.us.length := by lia
  have hwf := hrepY.1.wf
  have hwf2 := hrepY.1.wf2
  have har := hrepY.1.arena
  have hp : PayloadOK2 σ.store y.img.us := V.payload hrepY.2.1
  have hr24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [PMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  have hid := fun (_ : Unit) => (⟨hnd, hnp, hP, hrepY, hgeo, hext, hφ, hext_pk, h12, hlpa, hM, hsp24, h14e, h15e,
    hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka0, harea, hlb0, hka, hwS, hwB, hrH, hvb, hspb, hnb,
    hwB', hsl, hs71, htB, hwf, hwf2, har, hp, hr24⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _)
  clear hS hnd hnp hmem hP hrepY hgeo hext hφ hext_pk h12 hlpa hM hsp24 h14e h15e hdf hkept hal hge hlo h14 h15 hbx
    hbp hφn hφt hka0 harea hlb0 hka hwS hwB hrH hvb hspb hnb hwB' hsl hs71 htB hwf hwf2 har hp hr24
  xrun hk
  all_goals (refine match hid () with
    | ⟨hnd, hnp, hP, hrepY, hgeo, hext, hφ, hext_pk, h12, hlpa, hM, hsp24, h14e, h15e, hdf, hkept, hal, hge, hlo,
      h14, h15, hbx, hbp, hφn, hφt, hka0, harea, hlb0, hka, hwS, hwB, hrH, hvb, hspb, hnb, hwB', hsl, hs71, htB,
      hwf, hwf2, har, hp, hr24⟩ => ?_; clear hid)
  all_goals try (
    have hB1 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e vb)) := hbx ▸ htB
    simp only [hB1, ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32)] at *)
  all_goals try (
    have hjb3 : s.regs.rbx.toBitVec.toNat + 3 < y.img.us.length := (by lia)
    have hid := fun (_ : Unit) => (⟨hnd, hnp, hP, hrepY, hgeo, hext, hφ, hext_pk, h12, hlpa, hM, hsp24, h14e, h15e,
      hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka0, harea, hlb0, hka, hwS, hwB, hrH, hvb, hspb,
      hnb, hwB', hsl, hs71, htB, hwf, hwf2, har, hp, hr24, hB1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hnd hnp hP hrepY hgeo hext hφ hext_pk h12 hlpa hM hsp24 h14e h15e hdf hkept hal hge hlo h14 h15 hbx hbp
      hφn hφt hka0 harea hlb0 hka hwS hwB hrH hvb hspb hnb hwB' hsl hs71 htB hwf hwf2 har hp hr24 hB1
    xrun hk
    all_goals (refine match hid () with
      | ⟨hnd, hnp, hP, hrepY, hgeo, hext, hφ, hext_pk, h12, hlpa, hM, hsp24, h14e, h15e, hdf, hkept, hal, hge, hlo,
        h14, h15, hbx, hbp, hφn, hφt, hka0, harea, hlb0, hka, hwS, hwB, hrH, hvb, hspb, hnb, hwB', hsl, hs71, htB,
        hwf, hwf2, har, hp, hr24, hB1⟩ => ?_; clear hid))
  all_goals (try (
    have hB1 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.e vb)) := hbx ▸ htB
    have hbB1 : (y.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 &&& 2048#32 = 0#32) ↔
        fld (hdrAt y.img.us x.a.b) 11 1 = 0 := by rw [hbx]; exact big_iffU _
    have hwB1 : u64At y.img.us (s.regs.rbx.toBitVec.toNat + 2) = u64At y.img.us (x.a.b + 2) := by rw [hbx]
    simp only [hB1, hbB1, hwB1, bv0, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 5 < 32)] at *))
  all_goals try (exfalso; lia)
  all_goals try (
    obtain ⟨f, z, hfz⟩ := tag_app (v := vb) (by lia)
    subst hfz
    have hfw : y.img.us.getD (x.a.b + 1) 0#32 = BitVec.ofNat 32 f ∧
        y.img.us.getD (x.a.b + 2) 0#32 = BitVec.ofNat 32 z := fields_of_viewE har hvb
    obtain ⟨⟨vf, hvf⟩, ⟨vz, hvz⟩⟩ := app_live hwf hvb
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
    have hz32 : z < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvz)
    have hlo32 : y.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = y.hs.getD 71 0#32 := by assumption
    rw [hbx, hfw.1, ofNat32_eq hf32] at hlo32
    xcut (.both pa z σ y φ)
    · refine ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, h12, hlpa,
        ?_, live_of hvz, hM.trans (offT3_run (np_succ hvb (by rw [hlo32]; exact hs71)))⟩
      show (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = z
      rw [hbx]; exact unit_val hfw.2 hz32
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    obtain ⟨f, z, hfz⟩ := tag_app (v := vb) (by lia)
    subst hfz
    have hfw : y.img.us.getD (x.a.b + 1) 0#32 = BitVec.ofNat 32 f ∧
        y.img.us.getD (x.a.b + 2) 0#32 = BitVec.ofNat 32 z := fields_of_viewE har hvb
    obtain ⟨⟨vf, hvf⟩, ⟨vz, hvz⟩⟩ := app_live hwf hvb
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (live_of hvf)
    have hlo32 : ¬ y.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = y.hs.getD 71 0#32 := by assumption
    rw [hbx, hfw.1, ofNat32_eq hf32] at hlo32
    xcut (.out none σ y φ)
    · exact ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, rfl,
        hM.trans ((offT3_run (np_notsucc hwf hvb hs71 hlo32)).trans offT4_nr)⟩
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    have hz0 := lit_zero har hp hvb (by lia) (by lia) (by lia)
    xcut (.out none σ y φ)
    · exact ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, rfl,
        hM.trans ((offT3_run (np_zero (by rw [← hz0]; exact hvb))).trans offT4_nr)⟩
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals try (
    xcut (.out none σ y φ)
    · exact ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, rfl,
        hM.trans ((offT3_run (np_other hvb (by lia) (by lia))).trans offT4_nr)⟩
    · simp only [PMem]; rw [← h14, ← h15]; xsep hm
    all_goals decide)
  all_goals (
    obtain ⟨mm, hvm⟩ := lit_pos har hp hvb (by lia) (by lia)
    have hvb' : σ.store.viewE? x.a.b = some (.natLit (mm + 1)) := by rw [← hvm]; exact hvb
    refine wpS_callK V (by xtgt) hnp ⟨x.S, x.B, x.fe, y, σ, φ, x.e, x.lo, x.lim, ⟨x.a.b⟩⟩
      (F := ((s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec)) ∗ R)
      ?_ h14 h15 ?_ hrepY (Nat.le_trans hφ hφt) (Nat.le_trans hφ hφt) hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    · simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
      rw [← h14, ← h15]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbx, mm, hvb'⟩
    · show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp24, hr24]; lia
    · rw [hsp24, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp24, hr24]; lia
    · intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨yh, rfl⟩ := np_some hvb' hq1
      obtain ⟨hc1, hl1⟩ := resOH_code (v := some yh) (σ := σ1) hres1
      simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
      xrun hk
      xcut (.both pa yh σ1 x1 φ1)
      · exact ⟨pregs_step V hP rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
          ⟨hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, h12,
          fun h e => (hlpa h e).ext hext1, hc1, hl1 yh rfl, hM.trans (offT3_run hq1)⟩
      · simp only [PMem]; xsep hm
      all_goals decide
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14e h15e hkept (any_absorb hm'))))

set_option maxHeartbeats 4000000 in
theorem r_both {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (pa : Option Handle) (yh : Handle) (σ : RState)
    (y : KImg V) (φ : Nat) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) (.both pa yh σ y φ) := by
  xenter hk
  obtain ⟨hP, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, h12, hlpa, hsi, hlyh, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hsp24, -, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, hbx, hbp, hφn, hφt, hka0, harea, -, -, -⟩ :=
    hP0
  have hka := hka0.of_geom hgeo
  have hsl : cStackSlack = 331776 := rfl
  have hr24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [PMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rcases pa with _ | ha
  · have hr0 : s.regs.r12.toBitVec = 0#64 := (bv0 _).mpr h12
    xrun hk
    all_goals (try simp only [hr0] at *)
    all_goals (
      xcut (.out none σ y φ)
      · exact ⟨pregs_step V hP rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, rfl,
          hM.trans offT4_nl⟩
      · simp only [PMem]; rw [← h14, ← h15]; xsep hm
      all_goals decide)
  · have hla : LiveE σ.store ha := hlpa ha rfl
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
    have h1 := (span_of_viewE hrepY.1 hva).1
    have h12' : s.regs.r12.toBitVec.toNat = ha := h12
    xrun hk
    all_goals try (
      exfalso
      have hz : s.regs.r12.toBitVec = 0#64 := by assumption
      rw [hz] at h12'
      have : (0 : Nat) = ha := h12'
      lia)
    all_goals (
      refine wpS_callK V (by xtgt) hK.defeq ⟨x.S, x.B, x.fe, y, σ, φ, x.e, x.lo, x.lim, ⟨ha, yh, x.a.d⟩⟩
        (F := ((s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec)) ∗ R)
        ?_ h14 h15 ?_ hrepY (Nat.le_trans hφ hφn) (Nat.le_trans hφ hφt) hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
      · simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
        rw [← h14, ← h15]
        xent
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨h12', hsi, hbp, hla, hlyh⟩
      · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
        rw [hsp24, hr24]; lia
      · rw [hsp24, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact harea.below (by lia)
      · show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp24, hr24]; lia
      · intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
        xrun hk
        xcut (.out (some v3) σ3 x3 φ3)
        · exact ⟨pregs_step V hP rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl,
            ⟨hrep3, hgeo.trans hgeo3, hext.trans hext3, Nat.le_trans hφ3 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk)⟩, hres3, hM.trans (offT4_some hq3)⟩
        · simp only [PMem]; xsep hm
        all_goals decide
      · intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14e h15e hkept (any_absorb hm'))))

set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt ocode k) {n : Nat}
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (v : Option Bool) (σ : RState) (y : KImg V)
    (φ : Nat) :
    (ocuts V K n x R ra t).Region ((offsetC V K n).Outcome 0 x R ra t) (.out v σ y φ) := by
  xenter hk
  obtain ⟨hP, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, hrax, hM⟩ := hpre
  obtain ⟨hsp24, h13, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, -, -, -, -, -, harea, -, -, -⟩ := hP
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hsr' : X86WP.RdOK s.regs.rsp.toBitVec 32 := by rw [hsp24]; exact hsr
  have hsw' : X86WP.WrOK s.regs.rsp.toBitVec 32 := by rw [hsp24]; exact hsw
  simp only [PMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xend
  have hm2 : m ⊨ PMem V x R ra t y φ s.regs.rsp.toBitVec := by
    simp only [PMem]; rw [← h14, ← h15]; xsep hm
  refine rmC_ret (w := ra.toBitVec) v σ y φ ?_ hdf ⟨rfl, rfl, rfl, h13, h14e, h15e⟩ hkept
    ⟨hM, hrax, hrepY, hgeo, hext, hφ, hext_pk⟩ (o_mem V hsp24 (by lia) hm2)
  rw [hsp24]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **`defeq_offset` meets its contract** on the hand-written blocks. -/
theorem defeq_offset_meets_code {k : Nat} (hk : XInfixAt ocode k) {n : Nat} (hS : HSlots V)
    (hK : KnotMeets V K n) {nd : Nat} (hnd : nd + 32 ≤ cStackSlack)
    (hnp : (natPredC V nd).Meets 0 (Kraken.Labels.label! "nat_pred")) :
    (offsetC V K n).Meets 0 (Kraken.Labels.label! "defeq_offset") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ocuts V K n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hS x R ra t
      | .full => r_full V K hk hS x R ra t
      | .lits => r_lits V K hk hS hnd hnp x R ra t
      | .predb pa σ y φ => r_predb V K hk hS hnd hnp x R ra t pa σ y φ
      | .both pa yh σ y φ => r_both V K hk hK x R ra t pa yh σ y φ
      | .out v σ y φ => r_out V K hk x R ra t v σ y φ)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end Region2

end ConLecheX86.F2.Prove.F7.Offset
