import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Roots.SetNW
import ConLecheX86.Prove.Env.InstallQuotRA

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt SepProp
open ConLecheX86.Prove.Env.InstallQuot (D topAddr Copied TypeWords envWith thm0_of_crec rz_of_crec
  ra_name_node ra_live_lt ra_crecSize ra_c5Of ra_pk_hi ra_getD_drop ra_rsplit ra_put ra_put_len ra_put_other
  ra_put_take ra_drop_put ra_copied_step ra_copied_pad ra_even ra_odd ra_ne ra_succ ra_mul4 ra_rdi ra_v ra_v_toNat
  ra_cv_ind ra_tw_keep ra_crec ra_laid)

/-! ## The frame at the tail jump -/

/-- The frame handed to `env_lit_res`: the store's cells but its arena, the other tables, ENV,
DECL, the caller's frame. -/
def ra_frame (V : Tables2) (x : Args V) (S : BitVec 64) (img : StoreImg2) (vi : V.Img) (e : EnvImg) (R : SepProp) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗ V.cells S vi ∗ EnvCells S e ∗ ConLecheX86.Prove.F1.Decl.DeclCells S x.d ∗ R

/-! ## The post -/

/-- `QPost` from its witnesses and the cells. -/
theorem ra_qpost {V : Tables2} {x : Args V} {B S : BitVec 64} (c : CInfoH) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (img2 : StoreImg2) (e2 : EnvImg)
    (hp : quotAtHF2 x.st x.q x.cv = some (c, st1) ∧ StoreImgOK2 st1 img1 ∧ V.ok st1 img1 vi1 ∧ V.acc S vi1 ∧
      Grow2 x.img img1 ∧ x.E.declared st1 c.cv.name = false ∧ EnvRep st1 (EnvV.ofT x.E x.wk) img1 x.e)
    (hpush : PushOK img1 x.e c img2 e2) :
    (V.cells S vi1 ∗ ConLecheX86.Prove.F1.Decl.DeclCells S x.d ∗ (StoreCells2 B S img2 ∗ EnvCells S e2 ∗
      ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr img2.us x.hs c.cv.name) ∗
        X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)) ⊢ QPost V x B S := by
  unfold QPost
  refine entails_trans ?_ (sepExists_intro c)
  refine entails_trans ?_ (sepExists_intro st1)
  refine entails_trans ?_ (sepExists_intro img1)
  refine entails_trans ?_ (sepExists_intro vi1)
  refine entails_trans ?_ (pure_intro hp)
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold installPostL
  refine entails_trans ?_ (sepExists_intro img2)
  refine entails_trans ?_ (sepExists_intro e2)
  exact pure_intro hpush

/-! ## The CREC of `Quot` (k = 0) -/

theorem ra_grow_refl (img : StoreImg2) : Grow2 img img :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem ra_push {V : Tables2} {x : Args V} {ewsf : List (BitVec 64)}
    (hroom : x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2 ≤ x.e.ews.length)
    (hlen : ewsf.length = x.e.ews.length) (hagr : AgreeBelow x.e.ews ewsf x.e.et)
    (htw : TypeWords ewsf x.e.et x.cv.lps.length x.cv.name x.cv.type)
    (hcop : Copied x.d.bw ewsf (lpsOff V x) x.e.et (x.cv.lps.length + 1))
    (hlps : ConLecheX86.Prove.F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps)
    (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32) (het : 1 ≤ x.e.et)
    (hcap : x.e.ews.length ≤ 2 ^ 32) :
    PushOK x.img x.e (.indInfo x.cv quotCapsH) { x.img with us := setNW x.img.us x.cv.name x.e.et }
      (envWith x.e ewsf (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) := by
  have htw' := htw
  obtain ⟨h0, -, -, -, -, h5, -, -⟩ := htw'
  have hsz : crecSize ewsf x.e.et = (x.cv.lps.length + 2) / 2 + 2 + 6 := by
    rw [ra_crecSize, h0]; exact ra_pk_hi (by decide) (by omega)
  refine ⟨rfl, rfl, hlen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagr, ?_, hroom, ?_, ?_, ?_⟩
  · show x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2 = x.e.et + crecSize ewsf x.e.et
    rw [hsz]; omega
  · exact ra_crec htw hcop hlps rfl hname hty het (by omega)
  · show c5Of ewsf x.e.et = 0
    rw [ra_c5Of, h5]
    rfl
  · exact ⟨ra_laid htw hname het (by omega),
      thm0_of_crec (ra_crec htw hcop hlps rfl hname hty het (by omega)) (by simp [ckOf]),
      rz_of_crec (ra_crec htw hcop hlps rfl hname hty het (by omega)) (by simp [ckOf])⟩

variable [XHost]

/-- **The tail jump's outcomes**: a return of `env_lit_res` entered at `u` (the entry's stack,
callee-saved registers and machine constants) is a return of `env_install_quot` entered at `t`, when the callee's
post with the frame gives `QPost`. -/
theorem ra_tail {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {st : MachineState}
    {y : ConLecheX86.F2.Prove.Env.LitRes.Args} {R' : SepProp} (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec)
    (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u)
    (hE : ∀ v : MachineData, ConLecheX86.F2.Prove.Env.LitRes.litResC.post y u.noMem v ∗ R' ⊢
      QPost V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∗ R)
    (h : ConLecheX86.F2.Prove.Env.LitRes.litResC.Outcome D y R' ra u st) :
    (installQuotC V).Outcome D x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, trivial⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (hE _) h) h) hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · exact False.elim he

theorem ra_exit (hQ : QuotTypeFact)
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {e2 : EnvImg}
    (hsp : u.regs.rsp = t.regs.rsp) (hal : u.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : u.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u)
    (hdi : u.regs.rdi.toBitVec.toNat = x.cv.name) (hn32 : x.cv.name < 2 ^ 32)
    (hstk : StackAt D t.regs.rsp.toBitVec) (hst : Stat V x)
    (hacc : AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec)
    (hq : x.q = .type) (hdec : x.E.declared x.st x.cv.name = false)
    (hpush : PushOK x.img x.e (.indInfo x.cv quotCapsH) { x.img with us := setNW x.img.us x.cv.name x.e.et } e2)
    (hm : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
      (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et }
        x.vi e2 ∗ R)) :
    Runs (Kraken.Labels.label! "env_lit_res") u ((installQuotC V).Outcome D x R ra t) := by
  obtain ⟨hokx, hvok, hrep, hwk, hhok, -, -, hhit, -, -, -, -⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, hVa, -, -, hH⟩ := hacc
  have h14 : u.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : u.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hlen2 : (setNW x.img.us x.cv.name x.e.et).length = x.img.us.length := setNW_length _ _ _
  have hslot : ∀ k : WkN, (x.hs.getD k.idx 0#32).toNat + 5 ≤ (setNW x.img.us x.cv.name x.e.et).length := by
    intro k
    rw [(hhok k).2, hlen2]
    obtain ⟨v, hv⟩ := ra_name_node (hwk k)
    exact Nat.le_of_lt (name_word_lt hokx hv)
  have h101 : 101 ≤ x.hs.length := (hhok .stringOfByteArrayName).1
  have hlits : ∀ i ∈ LitRes.litSlots, LitRes.hsl x.hs i + 5 ≤ (setNW x.img.us x.cv.name x.e.et).length := by
    intro i hi
    simp only [LitRes.litSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hslot .natName
    · exact hslot .natZeroName
    · exact hslot .natSuccName
    · exact hslot .byteArrayName
    · exact hslot .byteArrayMkName
    · exact hslot .arrayName
    · exact hslot .arrayMkName
    · exact hslot .uint8Name
    · exact hslot .uint8OfNatName
    · exact hslot .listName
    · exact hslot .listNilName
    · exact hslot .listConsName
    · exact hslot .stringName
    · exact hslot .stringOfByteArrayName
    · exact hslot .charOfNatName
  have hqa : quotAtHF2 x.st x.q x.cv = some (.indInfo x.cv quotCapsH, x.st) := by
    rw [hq]; exact hQ hokx (by rw [← hq]; exact hhit)
  have hu : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  refine Contract.Meets.use (Contract.Meets.mono_room hlr (d' := 96) (by decide) (by decide))
    (x := ⟨setNW x.img.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩)
    (R := ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R)
    (ra := ra) ⟨?_, hdf, ?_⟩ ⟨hdi, hn32, h101, hlits⟩ ?_ ?_ ?_
  · exact hal
  · have hm3 : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 96) 96 ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
          X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗ ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗
          ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R) := by
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right ?_)) hm
      unfold CellsAt StoreCells2 ra_frame
      dsimp only
      xent
    have e : ConLecheX86.F2.Prove.Env.LitRes.litResC.pre ⟨setNW x.img.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩
        u.noMem =
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
          X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗
          ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) := by
      rw [ConLecheX86.F2.Prove.Env.LitRes.litResC_pre]
      rw [show u.noMem.regs = u.regs from rfl, h14, h15]
    rw [e]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h)
      (sat_split_retCell hm3)
  · show RdOK u.regs.r15.toBitVec (4 * (setNW x.img.us x.cv.name x.e.et).length) ∧
      RdOK (u.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧ WrOK (u.regs.r14.toBitVec + 704#64) 8
    rw [h14, h15, hlen2]
    exact ⟨hB, hH, hS.sub 704 8 (by omega)⟩
  · show StackAt 96 u.regs.rsp.toBitVec
    rw [hsp]
    exact hstk
  · intro st hst
    refine Eventually.done _ (ra_tail hu hsaved hkept (fun v => ?_) hst)
    show (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
        X86WP.Heap.pointsToWords32 (u.regs.r14.toBitVec + 8192#64) x.hs ∗
        ((u.regs.r14.toBitVec + 704#64) ↦₆₄
          ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr (setNW x.img.us x.cv.name x.e.et) x.hs x.cv.name)) ∗
        ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R ⊢ _
    rw [h14, h15]
    refine entails_trans ?_ (sepConj_mono_left (ra_qpost (B := t.regs.r15.toBitVec) (.indInfo x.cv quotCapsH)
      x.st x.img x.vi _ e2 ⟨hqa, hokx, hvok, hVa, ra_grow_refl _, hdec, hrep⟩ hpush))
    rw [ra_cv_ind]
    unfold StoreCells2 ra_frame
    dsimp only
    xent

set_option maxHeartbeats 4000000 in
theorem r_tcopy {k : Nat} (hk : XInfixAt code k) (hQ : QuotTypeFact)
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (img1 : StoreImg2)
    (ews : List (BitVec 64)) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) (.tcopy img1 ews) := by
  xenter hk
  obtain ⟨htop, hq, hr, himg1, hund, hroom, hcr⟩ := hpre
  subst himg1
  have htop0 := htop
  obtain ⟨hrsi, hrax, hr8, hr9, hlen, hagr, htw, hfit, hcop⟩ := hcr
  obtain ⟨hsp, hsaved, ⟨h14, h15, hdf, hkept⟩, hal, hdi, hst, hacc, hstk⟩ := htop
  have hst0 := hst
  have hacc0 := hacc
  obtain ⟨hokx, -, hrepx, -, -, hrcd, -, hhit, hjlt, -, htopl, hbcap⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, -, ⟨he1, -, -, -⟩, ⟨-, hd2, hd3⟩, hH⟩ := hacc
  rw [hr, hq] at hrcd
  obtain ⟨-, ⟨hname, hlps, hty⟩, -⟩ := hrcd
  have hcap := (Nat.le_of_lt hrepx.ews_cap)
  have hbl : lpsOff V x + (x.cv.lps.length + 2) / 2 ≤ x.d.top := hlps.1
  have hlps' : ConLecheX86.Prove.F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps := hlps
  have hn32 : x.cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
  have hty32 : x.cv.type < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, ht⟩ := hit_parts hokx.wf hhit
    exact ra_live_lt hokx.wf (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [ht]; rfl))
  have hstk' : StackAt D t.regs.rsp.toBitVec := by rw [← hsp]; exact hstk
  obtain ⟨i, hi⟩ : ∃ i, s.regs.r9.toBitVec.toNat = i := ⟨_, rfl⟩
  rw [hi] at hr9 hcop
  have hm4 : (s.regs.r9.toBitVec * 4#64).toNat = 4 * i := by rw [ra_mul4 (by omega), hi]
  have hs1 : (s.regs.r9.toBitVec + 1#64).toNat = i + 1 := by rw [ra_succ (by omega), hi]
  have hvv := ra_v_toNat x.d.bw (lpsOff V x) i
  have hdl1 : (x.d.bw.drop (lpsOff V x)).length = x.d.bw.length - lpsOff V x := List.length_drop ..
  have hel : (ews.drop x.e.et).length = ews.length - x.e.et := List.length_drop ..
  have hdl : (x.d.dw.drop (4 * x.j)).length = x.d.dw.length - 4 * x.j := List.length_drop ..
  have hwsi : RdOK s.regs.rsi.toBitVec (8 * (x.d.bw.length - lpsOff V x)) := by
    rw [hrsi]; exact hd3.sub _ _ (by omega)
  have hwax : WrOK s.regs.rax.toBitVec (8 * (ews.length - x.e.et)) := by
    rw [hrax]; exact he1.sub _ _ (by omega)
  have hwdi : RdOK s.regs.rdi.toBitVec (8 * (x.d.dw.length - 4 * x.j)) := by
    rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]; exact hd2.sub _ _ (by omega)
  simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
  rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
    ra_rsplit x.e.eb s.regs.rax.toBitVec ews x.e.et (by omega) hrax,
    ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
      (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega])]
  xrun hk
  ·
    rename_i hne
    have hne' := ra_ne hne
    have hlt : i + 1 < x.cv.lps.length + 1 := by omega
    xcut (.tcopy { x.img with us := setNW x.img.us x.cv.name x.e.et }
      (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)))
    · refine ⟨htop0, hq, hr, rfl, hund, hroom, hrsi, hrax, hr8, ?_, by rw [ra_put_len]; exact hlen,
        fun j hj => ?_, ra_tw_keep htw (fun q hq => ra_put_other (by omega)), hfit, ?_⟩
      · rw [hs1]; exact hlt
      · rw [ra_put_other (by omega)]; exact hagr j hj
      · rw [hs1]; exact ra_copied_step hcop (by omega) hvv
    · rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
        show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
      simp only [ra_getD_drop] at hm
      rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
        ra_v x.d.bw (lpsOff V x) i from rfl] at hm
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_len]
      xsep hm
    · rw [hs1, hi]; omega
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hev : BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 = 0#8 := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by omega
    have hpar : (i + 1) % 2 = 0 := by have := ra_even hev; rw [hs1] at this; exact this
    refine exit_runs (fun m hm => ?_)
    rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
      show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      ra_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi
          (envWith x.e (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i))
            (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) ∗ R) := by
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine ra_exit hQ hlr hsp hal hdf hsaved hkept ?_ hn32 hstk' hst0 hacc0 hq hund ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [ra_rdi, ra_getD_drop]; exact hname
    · exact ra_push hroom (by rw [ra_put_len]; exact hlen)
        (fun j hj => by rw [ra_put_other (by omega)]; exact hagr j hj)
        (ra_tw_keep htw (fun q hq => ra_put_other (by omega)))
        (by rw [show x.cv.lps.length + 1 = i + 1 by omega]; exact ra_copied_step hcop (by omega) hvv)
        hlps' hn32 hty32 hrepx.et_pos hcap
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hod : (BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 == 0#8) = false := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by omega
    have hpar : (i + 1) % 2 = 1 := by have := ra_odd hod; rw [hs1] at this; exact this
    have hm4' : ((s.regs.r9.toBitVec + 1#64) * 4#64).toNat = 4 * (i + 1) := by rw [ra_mul4 (by omega), hs1]
    refine exit_runs (fun m hm => ?_)
    rw [hm4', hm4, show (4 * (i + 1) + 48) / 8 = 6 + (i + 1) / 2 by omega,
      show (4 * (i + 1) + 48) % 8 = 4 * ((i + 1) % 2) by omega,
      show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
      show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      ra_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi
          (envWith x.e (ra_put (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32)
            (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) ∗ R) := by
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec
          (ra_put (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32) x.e.et
          (by rw [ra_put_len, ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_take, ra_put_len, ra_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine ra_exit hQ hlr hsp hal hdf hsaved hkept ?_ hn32 hstk' hst0 hacc0 hq hund ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [ra_rdi, ra_getD_drop]; exact hname
    · exact ra_push hroom (by rw [ra_put_len, ra_put_len]; exact hlen)
        (fun j hj => by rw [ra_put_other (by omega), ra_put_other (by omega)]; exact hagr j hj)
        (ra_tw_keep (ra_tw_keep htw (fun q hq => ra_put_other (by omega)))
          (fun q hq => ra_put_other (by omega)))
        (by
          rw [show x.cv.lps.length + 1 = i + 1 by omega]
          exact ra_copied_pad (ra_copied_step hcop (by omega) hvv) (by rw [ra_put_len]; omega))
        hlps' hn32 hty32 hrepx.et_pos hcap

end ConLecheX86.F2.Prove.Env.InstallQuot
