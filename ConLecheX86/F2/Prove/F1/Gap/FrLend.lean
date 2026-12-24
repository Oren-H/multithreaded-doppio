import ConLecheX86.F2.Prove.F1.Gap.FrHead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The two pieces of a stream: the input and the buffer of its last line. -/
abbrev two (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) : Chunks := [(b, B), (tb, T)]

/-- The bytes `L` at `a` are the end of one of the two pieces. -/
def InPiece (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) (a : BitVec 64) (L : List (BitVec 8)) : Prop :=
  (∃ o, o ≤ B.length ∧ a = b + BitVec.ofNat 64 o ∧ L = B.drop o) ∨ (∃ o, o ≤ T.length ∧ a = tb + BitVec.ofNat 64 o ∧ L = T.drop o)

omit [XHost] in
/-- The end of a read-only piece. -/
theorem ro_tail (a : BitVec 64) (bs : List (BitVec 8)) {o : Nat} (h : o ≤ bs.length) : (a ↦ᵣ bs) ⊢ ((a + BitVec.ofNat 64 o) ↦ᵣ bs.drop o) ∗ (a ↦ᵣ bs) := by
  have h1 := lend_split_fk a bs h
  exact dup_fk (X := (a ↦ᵣ bs.take o)) (ROPlain.pointsToBytesRO _ _) (Entails.of_eq (by rw [h1]; ac_rfl)) (Entails.of_eq (by rw [h1]; ac_rfl))

/-- What the caller passes beside the buffer. -/
def lendQ (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) (k : FarS) (a : BitVec 64) (L : List (BitVec 8)) (q : PImg V W) (t : MachineData) (X : SepProp) : SepProp :=
  ⌜k.cs = two b B tb T ∧ InPiece b B tb T a L⌝ ∗ (b ↦ᵣ B) ∗ X ∗ (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k.g) ∗ ConLecheX86.Prove.F1.Apply.MaskScr t.regs.r14.toBitVec ∗ FarCells t.regs.r14.toBitVec k.F)

/-- With the buffer lent, the reader's cells. -/
theorem lend_pre {b : BitVec 64} {B : List (BitVec 8)} {tb : BitVec 64} {T : List (BitVec 8)} {k : FarS} {a : BitVec 64} {L : List (BitVec 8)} {q : PImg V W} {t : MachineData} {X : SepProp} :
    (tb ↦ᵣ T) ∗ lendQ b B tb T k a L q t X ⊢ (a ↦ᵣ L) ∗ X ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q k := by
  unfold lendQ
  rw [sepConj_left_comm]
  refine Entails.pure_left fun ⟨hcs, hin⟩ => ?_
  unfold PCellsG
  rw [hcs]
  simp only [chunkCells, sepConj_emp]
  rcases hin with ⟨o, ho, rfl, rfl⟩ | ⟨o, ho, rfl, rfl⟩
  · refine frame_ent (F := ?f) (ro_tail b B ho) ?e ?_
    case e => xent
    xent
  · refine frame_ent (ro_tail tb T ho) (entails_refl _) (Entails.of_eq ?_)
    ac_rfl

/-- `lendQ` with its fact known. -/
theorem lendQ_eq {b : BitVec 64} {B : List (BitVec 8)} {tb : BitVec 64} {T : List (BitVec 8)} {k : FarS} {a : BitVec 64} {L : List (BitVec 8)} {q : PImg V W} {t : MachineData} {X : SepProp}
    (h1 : k.cs = two b B tb T) (h2 : InPiece b B tb T a L) :
    lendQ b B tb T k a L q t X = (b ↦ᵣ B) ∗ X ∗ (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k.g) ∗ ConLecheX86.Prove.F1.Apply.MaskScr t.regs.r14.toBitVec ∗ FarCells t.regs.r14.toBitVec k.F) :=
  pure_sepConj_of_true ⟨h1, h2⟩ _

/-! ## The line that is read lies in the two pieces -/

/-- The two pieces have no address in common. -/
def Apart (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) : Prop := ∀ x : BitVec 64, (x - tb).toNat < T.length → ¬ (x - b).toNat < B.length

omit [XHost] in
/-- A read-only piece beside an owned one. -/
theorem apart {m : DataMem} {b : BitVec 64} {B : List (BitVec 8)} {tb : BitVec 64} {T : List (BitVec 8)} {F : SepProp} (hB : B.length < 2 ^ 64)
    (h : m ⊨ (tb ↦ₛ T) ∗ (b ↦ᵣ B) ∗ F) : Apart b B tb T := by
  intro x hT hx
  obtain ⟨h, ⟨h1, h2, hd, -, hh1, h3, h4, -, h2e, hh3, -⟩, -⟩ := h
  rw [pointsToBytes_holds] at hh1
  rw [pointsToBytesRO_holds (by omega)] at hh3
  have e1 : h1.phys x = some (.rw T[(x - tb).toNat]) := by rw [hh1.2]; simp only [Heap.bytesK, dite_eq_left hT]
  have e2 := Lend.disj_none_of_rw hd e1
  rw [h2e, hh3] at e2
  simp only [Heap.union_phys, Heap.bytesK, dite_eq_left hx, Option.some_or] at e2
  cases e2

theorem InPiece.lineIn {b : BitVec 64} {B : List (BitVec 8)} {tb : BitVec 64} {T : List (BitVec 8)} {a : BitVec 64} {L : List (BitVec 8)} (hB : B.length < 2 ^ 64) (hT : T.length < 2 ^ 64)
    (ha : Apart b B tb T) (h : InPiece b B tb T a L) : LineIn (two b B tb T) a L := by
  have hoff : ∀ (c : BitVec 64) (o j : Nat), o + j < 2 ^ 64 → (c + BitVec.ofNat 64 o + BitVec.ofNat 64 j - c).toNat = o + j := by
    intro c o j hj
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
  intro j n hj
  rcases h with ⟨o, ho, rfl, rfl⟩ | ⟨o, ho, rfl, rfl⟩
  · rw [List.length_drop] at hj
    unfold readAt
    rw [hoff b o j (by omega), if_pos (show o + j + n ≤ B.length by omega), List.drop_drop]
  · rw [List.length_drop] at hj
    unfold readAt
    split
    · rename_i hc
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [List.take_zero, List.take_zero]
      · refine absurd ?_ (ha (tb + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (by rw [hoff tb o j (by omega)]; omega))
        dsimp only at hc; omega
    · unfold readAt
      rw [hoff tb o j (by omega), if_pos (show o + j + n ≤ T.length by omega), List.drop_drop]

/-! ## The list at the first call and behind the last one -/

/-- What stands beside the image at the first call. -/
abbrev k0 (x : FrArgsG V W) (T : List (BitVec 8)) (L : ListS) : FarS := ⟨x.m, x.m, false, two x.a.base x.a.B x.a.tb T, L.F, turnFars x.a.q.ids⟩

theorem ListAt.pok {x : FrArgsG V W} {L : ListS} {e : Nat} (h : ListAt x L e) (hs : Start x) (T : List (BitVec 8)) : POKG V W x.a.p (k0 x T L) x.a.q := by
  refine ⟨hs.1, hs.2.1, hs.2.2, farOK_begin hs.1 _ h.le h.len h.mask ?_ h.cN h.cL h.cE ?_⟩
  · show L.F.room.toNat < 2 ^ e ∨ e = 0
    rw [h.room]; exact room_ok h.le h.size
  · show AreaFree L.F.ws
    rw [h.ws]; exact h.free.take _

theorem ListAt.pacc {x : FrArgsG V W} {L : ListS} {e : Nat} (h : ListAt x L e) {B S : BitVec 64} (ha : PAcc V W B S x.a.q) {T : List (BitVec 8)} (hB : RdOK x.a.base x.a.B.length)
    (hT : RdOK x.a.tb T.length) (hN : ConLecheX86.Prove.F1.Apply.NamAcc S) : PAccG V W B S x.a.q (k0 x T L) := by
  refine ⟨ha, ?_, ?_, hN⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hB
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hT
      · cases hc
  · show WrOK L.F.base (8 * L.F.ws.length)
    rw [h.base]
    refine h.acc.within ?_
    have := h.fits
    rw [BitVec.sub_self, h.len]
    show 0 + _ ≤ _
    omega

/-- Behind the last call: the area again. -/
theorem ListAt.close {x : FrArgsG V W} {L : ListS} {e : Nat} (h : ListAt x L e) {T : List (BitVec 8)} {k : FarS} {p : PState} {q : PImg V W} (hk : (k0 x T L).keep k) (hok : POKG V W p k q) (S : BitVec 64) :
    (k.F.ws ++ L.rest).length = x.ws.length ∧ (k.g = false → k.m = k.r ∧ (k.F.cN, k.F.cL, k.F.cE) = (0#64, 0#64, 0#64) ∧ AreaFree (k.F.ws ++ L.rest)) ∧
      (FarCells S k.F ∗ ((x.far + BitVec.ofNat 64 (8 * L.F.ws.length)) ↦₆₄* L.rest) ⊢ AreaCells S x.far (k.F.cN, k.F.cL, k.F.cE) (k.F.ws ++ L.rest)) := by
  obtain ⟨-, hb, hl⟩ := hk
  have hl' : k.F.ws.length = 2 * 2 ^ e := hl.trans h.len
  refine ⟨?_, fun hg => ?_, ?_⟩
  · have := h.fits
    rw [List.length_append, hl', h.rest, List.length_drop]; omega
  · have hf := hok.2.2.2
    rw [hg] at hf
    obtain ⟨h1, h2, h3, h4, h5⟩ := farOK_end hf
    refine ⟨h1, by rw [h2, h3, h4], h5.append hl' ?_⟩
    rw [h.rest]; exact h.free.drop _
  · rw [h.len, show 8 * (2 * 2 ^ e) = 16 * 2 ^ e by omega]
    exact area_close (hb.trans h.base) hl'

/-! ## The two contracts -/

/-- What the caller keeps: the parse state's cells, the mark, the list. -/
def keepC (q' : PImg V W) (k' : FarS) (t : MachineData) : SepProp :=
  PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k'.g) ∗ ConLecheX86.Prove.F1.Apply.MaskScr t.regs.r14.toBitVec ∗ FarCells t.regs.r14.toBitVec k'.F

omit [XHost] in
theorem noro_keep (hV : ∀ S vi, SepProp.NoRO (V.cells S vi)) (q' : PImg V W) (k' : FarS) (t : MachineData) : SepProp.NoRO (keepC q' k' t) := by
  unfold keepC FarCells FarImg.words
  refine SepProp.NoRO.sepConj (noro_pcells_fk hV _ _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) (SepProp.NoRO.memRegion _ _)) (SepProp.NoRO.sepConj ?_ (SepProp.NoRO.pointsToWords64 _ _))))
  repeat' with_reducible apply SepProp.NoRO.sepConj
  all_goals exact SepProp.NoRO.pointsTo64 _ _

/-- What the caller keeps of `pg_line`'s post. -/
def pgKeep (room : Room) (a : PgArgsG V W) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜stepG room a.first (a.p, a.k.m) (line a.L) = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 a.q.img q'.img ∧ W.keep a.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeepW a.q.ids q'.ids ∧ a.k.keep k'⌝ ∗ keepC q' k' t

/-- What the caller keeps of `ps_lines`' post. -/
def lsKeep (room : Room) (a : LsArgsG V W) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜linesR (applyLineMF2 room) (a.p, a.k.m) a.ls = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 a.q.img q'.img ∧ W.keep a.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeepW a.q.ids q'.ids ∧ a.k.keep k'⌝ ∗ keepC q' k' t

/-- `pg_line` with the buffer lent. -/
theorem lend_pg {room : Room} {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi)) (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) :
    (lendC (pgLineG V W room) (fun _ _ => tb ↦ₛ T) (fun a t => lendQ b B tb T a.k a.base a.L a.q t W.ro) (pgKeep room)).Meets dc (Kraken.Labels.label! "pg_line") :=
  meets_lend hpg _ (fun _ _ => tb ↦ᵣ T) _ _ (fun _ _ => lends_bytes_fk _ _) (fun _ _ => lend_pre)
    (fun a t s => by
      refine Lend.post_sepExists fun p' => Lend.post_sepExists fun k' => Lend.post_sepExists fun q' => ?_
      refine Entails.pure_left fun hφ => ?_
      refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
      refine entails_trans (Q := keepC q' k' t ∗ ((a.base ↦ᵣ a.L) ∗ W.ro ∗ chunkCells k'.cs)) ?_ (sepConj_mono_right (entails_anyHeap _))
      unfold keepC PCellsG
      xent)
    (fun a t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_keep hV _ _ _))

/-- `ps_lines` with the buffer lent. -/
theorem lend_ps {room : Room} {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi)) (hps : (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick"))
    (b : BitVec 64) (B : List (BitVec 8)) (tb : BitVec 64) (T : List (BitVec 8)) :
    (lendC (psLinesG V W room) (fun _ _ => tb ↦ₛ T)
      (fun a t => lendQ b B tb T a.k a.base a.L a.q t ((PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro)) (lsKeep room)).Meets dc (Kraken.Labels.label! "ps_pick") :=
  meets_lend hps _ (fun _ _ => tb ↦ᵣ T) _ _ (fun _ _ => lends_bytes_fk _ _) (fun _ _ => entails_trans lend_pre (Entails.of_eq (by simp only [psLinesG]; ac_rfl)))
    (fun a t s => by
      refine Lend.post_sepExists fun p' => Lend.post_sepExists fun k' => Lend.post_sepExists fun q' => ?_
      refine Entails.pure_left fun hφ => ?_
      refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
      refine entails_trans (Q := keepC q' k' t ∗ ((a.base ↦ᵣ a.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ chunkCells k'.cs)) ?_ (sepConj_mono_right (entails_anyHeap _))
      unfold keepC PCellsG
      xent)
    (fun a t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_keep hV _ _ _))

end ConLecheX86.F2.Prove.F1.Gap
