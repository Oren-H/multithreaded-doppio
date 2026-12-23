import ConLecheX86.F2.Prove.Env.InstallV
import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.Env.InstallVW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreCells2 StoreAcc2 HotCells HotCellsApp2 pack)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (WkSlots LitView WkLitNames instStep)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt DeclAt CVAt LpsAt declTag)
open ConLecheX86.Prove.Env.InstallV (meets_refine_res getD_take_lt lim_eq eb_split KindRegs LsOK recCI cv_facts
  kind_ax kind_thm kind_defn lsOK_of_lpsAt declRest dw_split kAx_lt kThm_lt kDefn_lt)
open ConLecheX86.Prove.Env.InstallW (Kind kAx kThm kDefn)

namespace ConLecheX86.F2.Prove.Env.InstallV

/-! ## The ghost values and the contract -/

structure IVArgs where
  st : Store
  E : EnvT
  wk : Wk
  img : StoreImg2
  e : EnvImg
  hs : List (BitVec 32)
  lr : BitVec 64
  d : DeclImg
  k : Nat
  r : DeclH
  c : CInfoH

namespace IVArgs

def rw (y : IVArgs) : List (BitVec 64) := (y.d.dw.drop (4 * y.k)).take 4
/-- The lps list's word offset in BLOCK (`w1`'s high half). -/
def off (y : IVArgs) : Nat := (y.rw.getD 1 0#64).toNat / 2 ^ 32
/-- The u32 cells from the lps list on (`env_install_cv`'s `rsi`). -/
def ls (y : IVArgs) : List (BitVec 32) := halves (y.d.bw.drop y.off)
/-- `cvVC`'s ghost values. -/
def cvy (y : IVArgs) : CvVArgs := ⟨y.st, y.E, y.wk, y.img, y.e, y.hs, y.lr, y.ls, y.c⟩
/-- The machine contract's ghost values. -/
def mx (y : IVArgs) : ConLecheX86.F2.Prove.Env.InstallW.Args := ⟨y.cvy.mx, y.rw, y.d.bb, y.d.bw⟩
/-- The CREC's words a wrapper of kind `K` writes. -/
def W (K : Kind) (y : IVArgs) : List (BitVec 64) :=
  crecW (K.c0 y.rw) ((y.rw.getD 2 0#64).toNat % 2 ^ 32) (K.val y.rw) (K.c3 y.rw) y.cvy.mx
/-- The ENV image after the install. -/
def e' (K : Kind) (y : IVArgs) : EnvImg := installImg y.e (y.cvy.ewsW (y.W K)) (InstallCv.size y.cvy.mx)

theorem cvy_img (y : IVArgs) : y.cvy.img = y.img := rfl
theorem cvy_e (y : IVArgs) : y.cvy.e = y.e := rfl
theorem cvy_hs (y : IVArgs) : y.cvy.hs = y.hs := rfl
theorem cvy_lr (y : IVArgs) : y.cvy.lr = y.lr := rfl
theorem cvy_c (y : IVArgs) : y.cvy.c = y.c := rfl
theorem mx_cv (y : IVArgs) : y.mx.cv = y.cvy.mx := rfl
theorem mx_rw (y : IVArgs) : y.mx.rw = y.rw := rfl
theorem mx_bb (y : IVArgs) : y.mx.bb = y.d.bb := rfl
theorem mx_bw (y : IVArgs) : y.mx.bw = y.d.bw := rfl

theorem rw_length (y : IVArgs) (h : 4 * y.k + 4 ≤ y.d.dw.length) : y.rw.length = 4 := by
  unfold rw; rw [List.length_take, List.length_drop]; omega

theorem rw_getD (y : IVArgs) (j : Nat) (hj : j < 4) :
    y.rw.getD j 0#64 = y.d.dw.getD (4 * y.k + j) 0#64 := by
  unfold rw
  rw [getD_take_lt _ _ hj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

end IVArgs

def IVPre (y : IVArgs) : Prop :=
  RecAt y.d.dw y.d.bw y.d.top y.k y.r ∧ recCI y.r = some y.c ∧ y.c.cv.type < 2 ^ 32 ∧
    4 * y.k + 4 ≤ y.d.dw.length ∧ y.d.top ≤ y.d.bw.length ∧ y.d.bb.toNat + 8 * y.d.bw.length < 2 ^ 64 ∧
    CvPre y.cvy

variable [XHost]

def installVC (K : Kind) (tag : Nat) : Contract IVArgs where
  pre y t := vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.img y.e y.hs y.lr ∗ DeclCells t.regs.r14.toBitVec y.d
  args y t := t.regs.rdi.toBitVec = y.d.db + BitVec.ofNat 64 (32 * y.k) ∧ declTag y.r = tag ∧ IVPre y
  post y t _ := vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.cvy.img' (y.e' K) y.hs y.cvy.lr' ∗
    DeclCells t.regs.r14.toBitVec y.d
  res y _ s := s.regs.rax.toBitVec = y.e.eb + BitVec.ofNat 64 (8 * y.e.et) ∧
    StoreImgOK2 y.cvy.st' y.cvy.img' ∧
    ConLecheX86.F2.Prove.Env.EnvRep y.cvy.st' (EnvV.ofT y.cvy.E' y.wk) y.cvy.img' (y.e' K) ∧
    LitView y.cvy.st' y.cvy.lr' ∧
    ConLecheX86.F2.Prove.Env.InstallQuot.PushOK y.img y.e y.c y.cvy.img' { y.e' K with off := y.e.off }
  ends _ t a s := GiveUpAt t a s
  acc y t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∧ EnvAcc y.e ∧
    RdOK (t.regs.r14.toBitVec + 8192#64) (4 * y.hs.length) ∧ DeclAcc t.regs.r14.toBitVec y.d

/-! ## The cells -/

omit [XHost] in
/-- The view's cells at entry are the machine contract's and the rest. -/
theorem preW_eq (t : MachineData) (y : IVArgs) (het : y.e.et ≤ y.e.ews.length) (hdw : 4 * y.k + 4 ≤ y.d.dw.length)
    (hdi : t.regs.rdi.toBitVec = y.d.db + BitVec.ofNat 64 (32 * y.k)) :
    (vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.img y.e y.hs y.lr ∗ DeclCells t.regs.r14.toBitVec y.d) =
      ConLecheX86.F2.Prove.Env.InstallW.preW y.mx t ∗
        (restCv t.regs.r14.toBitVec y.img y.e ∗ declRest t.regs.r14.toBitVec y.d y.k) := by
  have hl : y.e.eb + BitVec.ofNat 64 (8 * y.e.ews.length) =
      y.e.eb + BitVec.ofNat 64 (8 * y.e.et) + BitVec.ofNat 64 (8 * (y.e.ews.drop y.e.et).length) := by
    rw [lim_eq, List.length_drop, Nat.add_sub_of_le het]
  unfold vcells ConLecheX86.F2.Prove.Env.InstallW.preW restCv declRest StoreCells2 EnvCells DeclCells InstallCv.lim
    InstallCv.top
  simp only [IVArgs.mx_cv, IVArgs.mx_rw, IVArgs.mx_bb, IVArgs.mx_bw, CvVArgs.mx_us, CvVArgs.mx_hs, CvVArgs.mx_lr,
    CvVArgs.mx_eb, CvVArgs.mx_et, CvVArgs.mx_fr, IVArgs.cvy_img, IVArgs.cvy_hs, IVArgs.cvy_lr, IVArgs.cvy_e]
  rw [eb_split y.e.eb y.e.ews y.e.et het, hl, dw_split y.d.db y.d.dw y.k hdw, hdi]
  unfold IVArgs.rw
  ac_rfl

theorem W_length (K : Kind) (y : IVArgs) (hcl : InstallCv.cnt y.cvy.mx + 1 ≤ y.ls.length) :
    (y.W K).length = InstallCv.size y.cvy.mx :=
  crecW_length _ _ _ _ _ hcl

/-- The machine contract's cells at return and the rest are the view's. -/
theorem postW_eq (K : Kind) (t : MachineData) (y : IVArgs) (het : y.e.et ≤ y.e.ews.length)
    (hdw : 4 * y.k + 4 ≤ y.d.dw.length) (hdi : t.regs.rdi.toBitVec = y.d.db + BitVec.ofNat 64 (32 * y.k))
    (hcl : InstallCv.cnt y.cvy.mx + 1 ≤ y.ls.length)
    (hsz : InstallCv.size y.cvy.mx ≤ (y.e.ews.drop y.e.et).length) :
    ConLecheX86.F2.Prove.Env.InstallW.postW K y.mx t ∗
        (restCv t.regs.r14.toBitVec y.img y.e ∗ declRest t.regs.r14.toBitVec y.d y.k) =
      (vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.cvy.img' (y.e' K) y.hs y.cvy.lr' ∗
        DeclCells t.regs.r14.toBitVec y.d) := by
  have hlen : (y.cvy.ewsW (y.W K)).length = y.e.ews.length := ewsW_length y.cvy _ het (W_length K y hcl) hsz
  have hsplit : (y.e.eb ↦₆₄* y.cvy.ewsW (y.W K)) = (y.e.eb ↦₆₄* y.e.ews.take y.e.et) ∗
      ((y.e.eb + BitVec.ofNat 64 (8 * y.e.et)) ↦₆₄*
        (y.W K ++ (y.e.ews.drop y.e.et).drop (InstallCv.size y.cvy.mx))) := by
    have h := X86WP.Heap.WordList.words_append y.e.eb (y.e.ews.take y.e.et)
      (y.W K ++ (y.e.ews.drop y.e.et).drop (InstallCv.size y.cvy.mx))
    rw [List.length_take, Nat.min_eq_left het] at h
    exact h
  have h1256 : y.e.eb + BitVec.ofNat 64 (8 * (y.e.et + InstallCv.size y.cvy.mx)) =
      y.e.eb + BitVec.ofNat 64 (8 * y.e.et) + BitVec.ofNat 64 (8 * InstallCv.size y.cvy.mx) := (lim_eq _ _ _).symm
  have h1264 : y.e.eb + BitVec.ofNat 64 (8 * (y.cvy.ewsW (y.W K)).length) =
      y.e.eb + BitVec.ofNat 64 (8 * y.e.et) + BitVec.ofNat 64 (8 * (y.e.ews.drop y.e.et).length) := by
    rw [hlen, lim_eq, List.length_drop, Nat.add_sub_of_le het]
  have hWeq : ConLecheX86.F2.Prove.Env.InstallW.hdrW K y.mx ++ join32 (InstallCv.cells y.mx.cv) = y.W K := rfl
  unfold ConLecheX86.F2.Prove.Env.InstallW.postW
  rw [hWeq]
  unfold vcells restCv declRest StoreCells2 EnvCells DeclCells InstallCv.lim InstallCv.top IVArgs.e' installImg
    CvVArgs.img' ConLecheX86.F2.Prove.Env.nameImg CvVArgs.lr' InstallCv.nameSet ConLecheX86.F2.Prove.Env.setNW
  dsimp only
  simp only [IVArgs.mx_cv, IVArgs.mx_rw, IVArgs.mx_bb, IVArgs.mx_bw, CvVArgs.mx_us, CvVArgs.mx_hs, CvVArgs.mx_lr,
    CvVArgs.mx_eb, CvVArgs.mx_et, CvVArgs.mx_fr, CvVArgs.mx_n, IVArgs.cvy_img, IVArgs.cvy_hs, IVArgs.cvy_lr,
    IVArgs.cvy_e, IVArgs.cvy_c]
  rw [hsplit, h1256, h1264, dw_split y.d.db y.d.dw y.k hdw, hdi]
  unfold IVArgs.rw
  ac_rfl

/-! ## The contract is met -/

theorem installVC_of_wC (K : Kind) (tag : Nat)
    (hK : ∀ y : IVArgs, DeclAt y.d.bw y.d.top (y.rw.getD 0 0#64) (y.rw.getD 1 0#64) (y.rw.getD 2 0#64)
      (y.rw.getD 3 0#64) y.r → declTag y.r = tag → recCI y.r = some y.c →
      KindRegs (K.c0 y.rw) (K.val y.rw) (K.c3 y.rw) y.c)
    (hK32 : ∀ rw : List (BitVec 64), K.c0 rw < 2 ^ 32 ∧ K.val rw < 2 ^ 32)
    {dd : Nat} {entry : Int64} (h : (ConLecheX86.F2.Prove.Env.InstallW.wC K).Meets dd entry) :
    (installVC K tag).Meets dd entry := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc hm
  obtain ⟨hdi, htag, hrec, hci, hty, hdw, htop, hbb, hpre⟩ := hargs
  have hpre' := hpre
  obtain ⟨hok, hR, ⟨v, hnode⟩, hfresh, hW, hWn, hhs, hL⟩ := hpre'
  obtain ⟨hsa, hea, hrH, hda⟩ := hacc
  have het : y.e.et ≤ y.e.ews.length := hR.et_le
  have hcap : y.e.ews.length ≤ 2 ^ 32 := Nat.le_of_lt hR.ews_cap
  have hgeo : 0 < y.e.eb.toNat ∧ y.e.eb.toNat + 8 * y.e.ews.length ≤ 2 ^ 64 := hR.eb_geom
  have hdrop : (y.e.ews.drop y.e.et).length = y.e.ews.length - y.e.et := List.length_drop ..
  have hd : DeclAt y.d.bw y.d.top (y.rw.getD 0 0#64) (y.rw.getD 1 0#64) (y.rw.getD 2 0#64) (y.rw.getD 3 0#64)
      y.r := by
    rw [IVArgs.rw_getD y 0 (by decide), IVArgs.rw_getD y 1 (by decide), IVArgs.rw_getD y 2 (by decide),
      IVArgs.rw_getD y 3 (by decide), Nat.add_zero]
    exact hrec
  obtain ⟨hn, hlps, htyw⟩ := cv_facts hd hci hty
  have hls : LsOK y.ls y.c.cv.lps := lsOK_of_lpsAt hlps htop
  have hkind := hK y hd htag hci
  have hcnt : InstallCv.cnt y.cvy.mx = y.c.cv.lps.length := hls.1
  have hcl : InstallCv.cnt y.cvy.mx + 1 ≤ y.ls.length := by rw [hcnt]; exact hls.2.1
  have hn32 : y.c.cv.name < 2 ^ 32 := by rw [← hn]; exact Nat.mod_lt _ (by decide)
  have hoff : y.off ≤ y.d.bw.length := by
    have := hlps.1
    unfold ConLecheX86.Prove.F1.Decl.lpsWords at this
    show (y.rw.getD 1 0#64).toNat / 2 ^ 32 ≤ y.d.bw.length
    omega
  refine ⟨y.mx, restCv t.noMem.regs.r14.toBitVec y.img y.e ∗ declRest t.noMem.regs.r14.toBitVec y.d y.k, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  ·
    show (vcells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec y.img y.e y.hs y.lr ∗
      DeclCells t.noMem.regs.r14.toBitVec y.d) ⊢ _
    rw [preW_eq t.noMem y het hdw hdi]
    exact Entails.refl _
  ·
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt hok hnode
    simp only [Handle] at hnw
    have hnw5 : y.cvy.c.cv.name + 5 ≤ y.cvy.img.us.length := by simp only [Handle]; omega
    refine ⟨IVArgs.rw_length y hdw, hn.symm, rfl, hoff, hbb, hnw5, hhs, litSlot_lt hok hW hWn, hcl, ?_, ?_⟩
    · show 8 * (y.e.et + (y.e.ews.drop y.e.et).length) < 2 ^ 64
      rw [hdrop]; omega
    · show y.e.et + (y.e.ews.drop y.e.et).length ≤ 2 ^ 32
      rw [hdrop]; omega
  ·
    have hrw := IVArgs.rw_length y hdw
    refine ⟨hsa.2.1, hrH, hsa.1.sub 704 8 (by omega), RdOK.of_wr (hsa.1.sub 1248 8 (by omega)),
      hsa.1.sub 1256 8 (by omega), RdOK.of_wr (hsa.1.sub 1264 8 (by omega)), ?_,
      RdOK.of_wr (hsa.1.sub 1112 8 (by omega)), RdOK.of_wr hda.2.2, ?_⟩
    · exact hea.1.sub (8 * y.e.et) (8 * (y.e.ews.drop y.e.et).length) (by rw [hdrop]; omega)
    · show RdOK t.noMem.regs.rdi.toBitVec (8 * y.rw.length)
      rw [hdi, hrw]
      exact RdOK.of_wr (hda.2.1.sub (32 * y.k) (8 * 4) (by omega))
  ·
    intro s hres
    obtain ⟨-, hsz⟩ := hres
    show ConLecheX86.F2.Prove.Env.InstallW.postW K y.mx t.noMem ∗ _ ⊢ _
    rw [postW_eq K t.noMem y het hdw hdi hcl hsz]
    exact Entails.refl _
  ·
    intro s hres
    obtain ⟨hax, hsz⟩ := hres
    obtain ⟨hk32, hx32⟩ := hK32 y.rw
    have hm := model_WP y.cvy _ _ _ _ hn32 hk32 (Nat.mod_lt _ (by decide)) hx32 htyw hkind hls hpre hsz
    exact ⟨hax, hm.2.1, hm.2.2.1, hm.2.2.2, hm.1⟩
  · intro a s h; exact h

/-! ## The four wrappers -/

theorem env_install_axiom_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_axiom k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kAx 1).Meets 0 (Kraken.Labels.label! "env_install_axiom") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_ax hci (Or.inl htag) y.rw) kAx_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_axiom_meets hk hcv)

/-- **`env_install_thm` at the view**: a theorem record (tag 3) installed as `thmInfo` (its value is not kept). -/
theorem env_install_thm_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_thm k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kThm 3).Meets 0 (Kraken.Labels.label! "env_install_thm") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_thm hci htag y.rw) kThm_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_thm_meets hk hcv)

/-- **`env_install_opaque` at the view**: an opaque record (tag 4) installed as `axiomInfo`. -/
theorem env_install_opaque_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_opaque k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kAx 4).Meets 0 (Kraken.Labels.label! "env_install_opaque") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_ax hci (Or.inr htag) y.rw) kAx_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_opaque_meets hk hcv)

/-- **`env_install_defn` at the view**: a definition record (tag 2) installed as `defnInfo` (value, hint, height). -/
theorem env_install_defn_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_defn k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kDefn 2).Meets 0 (Kraken.Labels.label! "env_install_defn") :=
  installVC_of_wC _ _ (fun _ hd htag hci => kind_defn hd hci htag) kDefn_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_defn_meets hk hcv)

end ConLecheX86.F2.Prove.Env.InstallV
