-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

@[expose] public section

namespace ConLecheX86.Model.Layout

def tableSha256 : String := "4dc85d86110e95ce0eda4ff70c02894b891dc0adc40a12d8a60069ba32bef41d"

def E_BVAR : Nat := 1
def E_FVAR : Nat := 2
def E_SORT : Nat := 3
def E_CONST : Nat := 4
def E_APP : Nat := 5
def E_LAM : Nat := 6
def E_PI : Nat := 7
def E_LET : Nat := 8
def E_NATLIT : Nat := 9
def E_STRLIT : Nat := 10
def E_PROJ : Nat := 11
def L_ZERO : Nat := 16
def L_SUCC : Nat := 17
def L_MAX : Nat := 18
def L_IMAX : Nat := 19
def L_PARAM : Nat := 20
def L_LIST : Nat := 21
def N_ANON : Nat := 24
def N_STR : Nat := 25
def N_NUM : Nat := 26
def T_STR : Nat := 28
def T_NAT : Nat := 29
def HDR_TAG_MASK : Nat := 255
def F_FVAR : Nat := 256
def F_LPARAM : Nat := 512
def F_NRES : Nat := 1024
def F_BIGNAT : Nat := 2048
def F_OR_MASK : Nat := 1792
def RANGE_SHIFT : Nat := 16
def RANGE_SAT : Nat := 65535
def RANGE_FIELD : Nat := 4294901760
def HEIGHT_SHIFT : Nat := 12
def HEIGHT_SAT : Nat := 15
def HEIGHT_FIELD : Nat := 61440
def HEIGHT_ONE : Nat := 4096
def SIZE_LEAF : Nat := 1
def AUX_SHIFT : Nat := 32
def OFF_HDR : Nat := 0
def OFF_RANGE16 : Nat := 2
def OFF_HCLASS8 : Nat := 1
def OFF_AUX : Nat := 4
def OFF_W1 : Nat := 8
def OFF_W1_HI : Nat := 12
def OFF_W2 : Nat := 16
def OFF_W3 : Nat := 24
def OFF_W3_HI : Nat := 28
def NW_BVAR : Nat := 3
def NW_APP : Nat := 3
def NW_BIN : Nat := 3
def NW_LET : Nat := 4
def NW_PROJ : Nat := 4
def SLOT_BYTES : Nat := 16
def SLOT_KEY : Nat := 0
def SLOT_H : Nat := 8
def SLOT_HOT_BYTES : Nat := 4
def SLOT_HOT_ALIGN : Int := -4
def SLOT_GEN_BYTES : Nat := 8
def SLOT_GEN_ALIGN : Int := -8
def HC_BIN : Nat := 11400714819323198485
def BVAR_LIMIT : Nat := 65536
def S_ENTRY_RSP : Nat := 0
def S_SAVE_RBX : Nat := 8
def S_SAVE_RBP : Nat := 16
def S_SAVE_R12 : Nat := 24
def S_SAVE_R13 : Nat := 32
def S_SAVE_R14 : Nat := 40
def S_SAVE_R15 : Nat := 48
def S_STACK_LIMIT : Nat := 56
def S_FUEL : Nat := 64
def S_ARENA_TOP : Nat := 72
def S_ARENA_LIMIT : Nat := 80
def S_TAPP_BASE : Nat := 128
def S_TAPP_MASK : Nat := 136
def S_TAPP_SHIFT : Nat := 144
def S_TAPP_COUNT : Nat := 152
def S_TAPP_LIMIT : Nat := 160
def S_TLAM_BASE : Nat := 192
def S_TLAM_MASK : Nat := 200
def S_TLAM_SHIFT : Nat := 208
def S_TLAM_COUNT : Nat := 216
def S_TLAM_LIMIT : Nat := 224
def S_TPI_BASE : Nat := 256
def S_TPI_MASK : Nat := 264
def S_TPI_SHIFT : Nat := 272
def S_TPI_COUNT : Nat := 280
def S_TPI_LIMIT : Nat := 288
def S_BVAR_BASE : Nat := 384
def S_IR_TOP : Nat := 448
def S_IR_K : Nat := 456
def S_IR_ONE : Nat := 464
def S_SIZE : Nat := 4096
def RANGE_ONE : Nat := 65536
def HDR_BVAR0 : Nat := 4097
def S_TGEN_BASE : Nat := 320
def S_TGEN_MASK : Nat := 328
def S_TGEN_SHIFT : Nat := 336
def S_TGEN_COUNT : Nat := 344
def S_TGEN_LIMIT : Nat := 352
def S_IR_ONE_END : Nat := 468
def S_ILIFT_TOP : Nat := 472
def S_ILIFT_K : Nat := 480
def F_PROJ_KEEP : Nat := 4294903552
def F_NRES_BIT : Nat := 10
def S_WBASE : Nat := 512
def S_IN_LEN : Nat := 520
def S_OVL_GEN : Nat := 528
def S_WALK_GEN : Nat := 532
def S_OVL_N : Nat := 536
def S_OVLREC_TOP : Nat := 544
def S_XREC_TOP : Nat := 552
def S_XMAP_MASK : Nat := 560
def S_XMAP_SHIFT : Nat := 568
def S_XMAP_COUNT : Nat := 576
def S_XMAP_LIMIT : Nat := 584
def S_PAIR_MASK : Nat := 592
def S_PAIR_SHIFT : Nat := 600
def S_RULET_MASK : Nat := 608
def S_RULET_SHIFT : Nat := 616
def S_LEQV_MASK : Nat := 624
def S_LEQV_SHIFT : Nat := 632
def S_INST_MASK : Nat := 640
def S_INST_SHIFT : Nat := 648
def S_LOCAL_MASK : Nat := 656
def S_LOCAL_SHIFT : Nat := 664
def S_LIMB_TOP : Nat := 672
def S_XSTK_TOP : Nat := 680
def S_XSTK_LIMIT : Nat := 688
def S_NOPS_BASE : Nat := 696
def S_LIT_RES : Nat := 704
def S_LIMB_BASE : Nat := 712
def S_LIMB_CAP : Nat := 720
def S_BOOL_TRUE : Nat := 728
def S_BOOL_FALSE : Nat := 736
def S_TAIL_BASE : Nat := 744
def S_LIST_BASE : Nat := 752
def S_LIST_TOP : Nat := 760
def S_LIST_LIMIT : Nat := 768
def S_IND_BASE : Nat := 776
def S_IND_TOP : Nat := 784
def S_IND_LIMIT : Nat := 792
def S_RULE_BASE : Nat := 800
def S_RULE_TOP : Nat := 808
def S_RULE_LIMIT : Nat := 816
def S_ORD_BASE : Nat := 824
def S_ORD_LIMIT : Nat := 832
def S_NMAP_BASE : Nat := 1024
def S_LMAP_BASE : Nat := 1032
def S_EMAP_BASE : Nat := 1040
def S_NNAMES : Nat := 1048
def S_NLVLS : Nat := 1056
def S_NEXPRS : Nat := 1064
def S_IDMAP_CAP : Nat := 1072
def S_DECL_BASE : Nat := 1080
def S_DECL_N : Nat := 1088
def S_DECL_CAP : Nat := 1096
def S_DECL_IN0 : Nat := 1104
def S_BLOCK_BASE : Nat := 1112
def S_BLOCK_TOP : Nat := 1120
def S_BLOCK_CAP : Nat := 1128
def S_NOPS_N : Nat := 1136
def S_PICK : Nat := 1144
def S_ORDER_BASE : Nat := 1192
def S_ORDER_N : Nat := 1200
def S_LREC : Nat := 1280
def LR_KIND : Nat := 0
def LR_INDEX : Nat := 8
def LR_F0 : Nat := 16
def LR_F1 : Nat := 24
def LR_F2 : Nat := 32
def LR_F3 : Nat := 40
def LR_F4 : Nat := 48
def LR_F5 : Nat := 56
def LR_F6 : Nat := 64
def LR_F7 : Nat := 72
def LR_F8 : Nat := 80
def LR_F9 : Nat := 88
def W_S : Nat := 0
def W_NOPS : Nat := 2097152
def W_BVAR : Nat := 3145728
def W_OVL : Nat := 4194304
def W_OVLMAP : Nat := 20971520
def W_OVLREC : Nat := 67108864
def W_STACK_LO : Nat := 1073741824
def W_STACK_HI : Nat := 5368709120
def W_XSTK : Nat := 5368709120
def W_LIMB : Nat := 7516192768
def W_RULET : Nat := 9663676416
def W_LEQV : Nat := 9932111872
def W_INST : Nat := 10200547328
def W_WALK : Nat := 10468982784
def W_LOCAL : Nat := 10485760000
def W_IB : Nat := 33285996544
def C_IB : Nat := 1073741824
def S_IB_BASE : Nat := 936
def S_IB_TOP : Nat := 944
def S_IB_LIMIT : Nat := 952
def W_PAIR : Nat := 10737418240
def W_DECL : Nat := 12884901888
def W_BLOCK : Nat := 21474836480
def W_ORDER : Nat := 30064771072
def W_TAIL : Nat := 31138512896
def W_INDBUF : Nat := 31406948352
def W_RULEBUF : Nat := 31675383808
def W_LISTBUF : Nat := 31943819264
def W_NMAP : Nat := 34359738368
def W_LMAP : Nat := 51539607552
def W_EMAP : Nat := 68719476736
def W_XREC : Nat := 85899345920
def W_XMAP : Nat := 103079215104
def W_ARENA : Nat := 137438953472
def W_TAPP : Nat := 171798691840
def W_TLAM : Nat := 188978561024
def W_TPI : Nat := 206158430208
def W_TGEN : Nat := 223338299392
def W_END : Nat := 283467841536
def C_STACK_SLACK : Nat := 1048576
def C_NOPS : Nat := 65536
def C_OVL : Nat := 1048576
def C_OVLREC : Nat := 201326592
def C_OVLMAP_LOG : Nat := 21
def C_XSTK : Nat := 2147483648
def C_LIMB : Nat := 2147483648
def C_DECL : Nat := 268435456
def C_BLOCK : Nat := 1073741824
def C_PBUF : Nat := 268435456
def C_IDMAP : Nat := 4294967296
def C_XREC : Nat := 536870912
def C_WALK_KINDS : Nat := 16
def C_WALK_BYTES : Nat := 1048576
def C_KFP_SHIFT : Nat := 16
def C_TAPP_KFP : Nat := 45875
def C_TLAM_KFP : Nat := 2949
def C_TPI_KFP : Nat := 2425
def C_TGEN_KFP : Nat := 2097
def C_TINT_MINLOG : Nat := 20
def C_TAPP_MINLOG : Nat := 28
def C_TLAM_MINLOG : Nat := 26
def C_TPI_MINLOG : Nat := 24
def C_TGEN_MINLOG : Nat := 23
def C_TINT_MAXLOG : Nat := 31
def C_XMAP_DIVLOG : Nat := 8
def C_XMAP_MINLOG : Nat := 16
def C_XMAP_MAXLOG : Nat := 31
def C_PAIR_DIVLOG : Nat := 8
def C_PAIR_MINLOG : Nat := 12
def C_PAIR_MAXLOG : Nat := 26
def C_SIDE_DIVLOG : Nat := 10
def C_SIDE_MINLOG : Nat := 10
def C_SIDE_MAXLOG : Nat := 24
def S_IN : Nat := 1408
def S_PINS : Nat := 1416
def S_PINS_LEN : Nat := 1424
def S_PICK2 : Nat := 1432
def S_NFIRST : Nat := 1496
def S_NNATOP : Nat := 1600
def S_HOISTIX_BASE : Nat := 1608
def S_STRBUF_BASE : Nat := 1616
def S_WK : Nat := 1664
def W_HOISTIX : Nat := 257698037760
def W_STRBUF : Nat := 32480690176
def W_ORD : Nat := 32749125632
def C_HOISTIX : Nat := 17179869184
def C_STRBUF : Nat := 268435456
def C_ORD : Nat := 67108864
def NF_OFF : Nat := 20
def NF_NUM_MASK : Nat := 31
def NF_PRE_EQ : Nat := 1
def NF_PRE_NAT : Nat := 2
def NF_PRE_EMPTY : Nat := 3
def NF_PRE_FALSE : Nat := 4
def NF_PRE_AND : Nat := 5
def NF_PRE_BOOL : Nat := 6
def NF_OP_BASE : Nat := 8
def NF_OP_DIVMOD : Nat := 15
def NF_ANDPIN : Nat := 128
def DK_AX : Nat := 1
def DK_DEF : Nat := 2
def DK_THM : Nat := 3
def DK_OPQ : Nat := 4
def DK_QUOT : Nat := 5
def DK_IND : Nat := 6
def DSUB_SHIFT : Nat := 8
def DF_NATOP : Nat := 65536
def DF_ANDPIN : Nat := 131072
def DNP_SHIFT : Nat := 32
def DECL_WORDS : Nat := 4
def BH_NCTORS_SHIFT : Nat := 16
def BH_NRECS_SHIFT : Nat := 32
def CI_WORDS : Nat := 4
def RULE_WORDS : Nat := 2
def CI_INDI : Nat := 1
def CI_CTOR : Nat := 2
def CI_REC : Nat := 3
def CIF_PRESENT : Nat := 256
def CIF_IMPRED : Nat := 512
def CIF_K : Nat := 1024
def CIF_PROJ : Nat := 2048
def CIF_ETA : Nat := 4096
def CIF_LARGE : Nat := 8192
def CIF_RECK : Nat := 256
def NW_SORT : Nat := 3
def NW_FVAR : Nat := 3
def NW_CONST : Nat := 4
def NW_NATLIT : Nat := 3
def NW_BIGNAT_BASE : Nat := 5
def NW_STRLIT : Nat := 3
def NW_LEVEL : Nat := 3
def NW_LLIST_BASE : Nat := 2
def NW_NAME : Nat := 3
def NW_NNUM : Nat := 4
def NW_STR_BASE : Nat := 2
def HDR_SORT0 : Nat := 4099
def HDR_CONST0 : Nat := 4100
def HDR_FVAR0 : Nat := 4354
def HDR_NATLIT0 : Nat := 4105
def HDR_STRLIT0 : Nat := 4106
def HDR_LZERO : Nat := 1040
def HDR_LSUCC0 : Nat := 1041
def HDR_LMAX0 : Nat := 1042
def HDR_LIMAX0 : Nat := 1043
def HDR_LPARAM : Nat := 1556
def HDR_LLIST0 : Nat := 1045
def HDR_NANON : Nat := 1048
def HDR_NSTR : Nat := 1049
def HDR_NNUM : Nat := 1050
def HDR_STR0 : Nat := 1052
def F_LP_NRES : Nat := 1536
def LIT_NAT_BIT : Nat := 1
def LIT_STR_BIT : Nat := 2
def OFF_PAYLOAD : Nat := 16
def LEN32_SHIFT : Nat := 32
def HASH_FIX_MASK : Nat := 2147483647
def HASH_VAR_BIT : Int := -2147483648
def KEY_OFF_BIGNAT : Nat := 3
def LK_NAME_STR : Nat := 1
def LK_NAME_NUM : Nat := 2
def LK_LVL_SUCC : Nat := 3
def LK_LVL_MAX : Nat := 4
def LK_LVL_IMAX : Nat := 5
def LK_LVL_PARAM : Nat := 6
def LK_E_BVAR : Nat := 7
def LK_E_SORT : Nat := 8
def LK_E_CONST : Nat := 9
def LK_E_APP : Nat := 10
def LK_E_LAM : Nat := 11
def LK_E_PI : Nat := 12
def LK_E_LET : Nat := 13
def LK_E_PROJ : Nat := 14
def LK_E_NATVAL : Nat := 15
def LK_E_STRVAL : Nat := 16
def LK_AXIOM : Nat := 17
def LK_DEF : Nat := 18
def LK_THM : Nat := 19
def LK_OPAQUE : Nat := 20
def LK_QUOT : Nat := 21
def LK_IND : Nat := 22
def LK_HEADER : Nat := 23
def HDR_BIGNAT0 : Nat := 6153
def HDR_NAT0 : Nat := 29
def OFF_NAT_K : Nat := 32
def OFF_NAT_LIMBS : Nat := 40
def IB_SEEN : Nat := 0
def IT_ALL : Nat := 8
def IT_CTORS : Nat := 24
def IT_ISREC : Nat := 40
def IT_ISREFLEXIVE : Nat := 48
def IT_ISUNSAFE : Nat := 56
def IT_LPS : Nat := 64
def IT_NAME : Nat := 80
def IT_NUMINDICES : Nat := 88
def IT_NUMNESTED : Nat := 96
def IT_NUMPARAMS : Nat := 104
def IT_TYPE : Nat := 112
def IT_ISIMPREDICATIVE : Nat := 120
def IT_ISK : Nat := 128
def IT_HASPROJECTIONS : Nat := 136
def IT_HASETA : Nat := 144
def IT_HASLARGEELIM : Nat := 152
def IT_FLAG_BITS : Nat := 63488
def IT_SIZE : Nat := 160
def IC_CIDX : Nat := 8
def IC_INDUCT : Nat := 16
def IC_ISUNSAFE : Nat := 24
def IC_LPS : Nat := 32
def IC_NAME : Nat := 48
def IC_NUMFIELDS : Nat := 56
def IC_NUMPARAMS : Nat := 64
def IC_TYPE : Nat := 72
def IC_HAS_CIDX : Nat := 1
def IC_HAS_INDUCT : Nat := 2
def IC_SIZE : Nat := 80
def IR_ALL : Nat := 8
def IR_ISUNSAFE : Nat := 24
def IR_K : Nat := 32
def IR_LPS : Nat := 40
def IR_NAME : Nat := 56
def IR_NUMINDICES : Nat := 64
def IR_NUMMINORS : Nat := 72
def IR_NUMMOTIVES : Nat := 80
def IR_NUMPARAMS : Nat := 88
def IR_RULES : Nat := 96
def IR_TYPE : Nat := 112
def IR_SIZE : Nat := 120
def IU_CTOR : Nat := 8
def IU_NFIELDS : Nat := 16
def IU_RHS : Nat := 24
def IU_SIZE : Nat := 32
def II_ALL : Nat := 8
def II_CTORS : Nat := 24
def II_ISUNSAFE : Nat := 40
def II_RECS : Nat := 48
def II_TYPES : Nat := 64
def II_SIZE : Nat := 80
def OD_CTOR : Nat := 0
def OD_TYPE : Nat := 8
def OD_SIZE : Nat := 16
def IT_ALL_N : Nat := 16
def IT_CTORS_N : Nat := 32
def IT_LPS_N : Nat := 72
def IC_LPS_N : Nat := 40
def IR_ALL_N : Nat := 16
def IR_LPS_N : Nat := 48
def IR_RULES_N : Nat := 104
def WM_SLOT_KEY : Nat := 0
def WM_SLOT_GEN : Nat := 8
def WM_SLOT_RES : Nat := 12
def LB_SLOT_KEY : Nat := 0
def LB_SLOT_W : Nat := 8
def LB_SLOT_RES : Nat := 12
def WM_IDX_SHIFT : Nat := 44
def WM_IDX_ALIGN : Int := -16
def WM_KEY_D_SHIFT : Nat := 32
def WM_KEY_K_SHIFT : Nat := 48
def WM_K_LIMIT : Nat := 65536
def S_PN_BASE : Nat := 840
def S_PN_N : Nat := 848
def S_PN_NEXT : Nat := 856
def S_PN_SLOT : Nat := 864
def S_BIH : Nat := 8192
def C_BIH : Nat := 4096
def W_PN : Nat := 268435456
def C_PN : Nat := 8388608
def ARENA_TOP_INIT : Nat := 1
def ANS_ACCEPT : Nat := 0
def ANS_REJECT : Nat := 1
def ANS_DECLINE : Nat := 2
def ANS_NOCLAIM : Nat := 3
def E0_WALIGN_MASK : Nat := 2097151
def E0_FUEL_START : Nat := 4611686018427387904
def S_XMAP_BASE : Nat := 880
def S_XREC_BASE : Nat := 888
def S_PAIR_BASE : Nat := 896
def S_RULET_BASE : Nat := 904
def S_LEQV_BASE : Nat := 912
def S_INST_BASE : Nat := 920
def S_WALK_BASE : Nat := 928
def S_WORK_LEN : Nat := 1208
def S_STACK_TOP : Nat := 1216
def S_SCR_BASE : Nat := 2048
def S_SCR_MARK : Nat := 2056
def S_TAPP_MARK : Nat := 2064
def S_TLAM_MARK : Nat := 2072
def S_TPI_MARK : Nat := 2080
def S_TGEN_MARK : Nat := 2088
def S_FLUSH_N : Nat := 2096
def S_PROMO_TOP : Nat := 2104
def S_PROMO_LIMIT : Nat := 2112
def S_JRN_BASE : Nat := 2120
def S_JRN_TOP : Nat := 2128
def S_JRN_LIMIT : Nat := 2136
def S_WM_SINK : Nat := 1376
def PN_SET_OFF : Nat := 0
def PN_SET_MAX : Nat := 8
def PS_SHIFT : Nat := 11
def PS_BYTES : Nat := 2048
def PS_TOOL : Nat := 0
def PS_OP : Nat := 128
def PS_OPB : Nat := 128
def OP_PIN : Nat := 0
def OP_NPRF : Nat := 8
def OP_NTP : Nat := 16
def OP_PRF : Nat := 32
def OP_PRF_MAX : Nat := 8
def OP_TP : Nat := 96
def OP_TP_MAX : Nat := 4
def PN_LL_OFF : Nat := 16384
def PN_LL_MAX : Nat := 4096
def PN_TMP_OFF : Nat := 32768
def PN_TMP_MAX : Nat := 131072
def PN_BUF_OFF : Nat := 2097152
def PN_BUF_LMAX : Nat := 4194288
def PN_SORT_NAME : Nat := 1
def PN_SORT_LEVEL : Nat := 2
def PN_SORT_EXPR : Nat := 3
def PN_SLOT_NAME : Nat := 4294967296
def PN_SLOT_LEVEL : Nat := 8589934592
def PN_SLOT_EXPR : Nat := 12884901888
def E0_BOOT_TOP : Nat := 2097152
def W_ENTRY_STK_TOP : Nat := 67108864
def S_TAIL_LIMIT : Nat := 1224
def S_STRBUF_LIMIT : Nat := 1232
def WALK_MEMO_MIN_HEIGHT : Nat := 2
def WALK_MEMO_ROOT_MIN_HEIGHT : Nat := 15
def WM_ROOT_MIN8 : Nat := 240
def WM_HDR_MIN : Nat := 8192
def WM_OFF_ABS : Nat := 2097152
def WM_OFF_LIFT : Nat := 3145728
def WM_OFF_ILIFT : Nat := 4194304
def WM_OFF_CRES : Nat := 5242880
def WM_OFF_LPD : Nat := 6291456
def BIW_DST_SHIFT : Nat := 8
def BIW_A_SHIFT : Nat := 24
def BIW_B_SHIFT : Nat := 44
def BIW_A_MASK : Nat := 1048575
def BIOP_STR : Nat := 1
def BIOP_NANON : Nat := 2
def BIOP_NSTR : Nat := 3
def BIOP_LZERO : Nat := 4
def BIOP_LSUCC : Nat := 5
def BIOP_LMAX : Nat := 6
def BIOP_LPARAM : Nat := 7
def BIOP_LLIST : Nat := 8
def BIOP_SORT : Nat := 9
def BIOP_CONST : Nat := 10
def BIOP_BVAR : Nat := 11
def BIOP_FVAR : Nat := 12
def BIOP_APP : Nat := 13
def BIOP_LAM : Nat := 14
def BIOP_PI : Nat := 15
def BIOP_COPY : Nat := 16
def BIOP_LIT : Nat := 17
def BIOP_FLAG : Nat := 18
/-- H slot: the name (str anon "Eq") (byte offset from r14; slot 0) -/
def BI_N_EQ : Nat := 8192
/-- H slot: the name (str (str anon "Eq") "refl") (byte offset from r14; slot 1) -/
def BI_N_EQ_REFL : Nat := 8196
/-- H slot: the name (str (str anon "Eq") "rec") (byte offset from r14; slot 2) -/
def BI_N_EQ_REC : Nat := 8200
/-- H slot: the name (str anon "Nat") (byte offset from r14; slot 3) -/
def BI_N_NAT : Nat := 8204
/-- H slot: the name (str (str anon "Nat") "zero") (byte offset from r14; slot 4) -/
def BI_N_NAT_ZERO : Nat := 8208
/-- H slot: the name (str (str anon "Nat") "succ") (byte offset from r14; slot 5) -/
def BI_N_NAT_SUCC : Nat := 8212
/-- H slot: the name (str (str anon "Nat") "rec") (byte offset from r14; slot 6) -/
def BI_N_NAT_REC : Nat := 8216
/-- H slot: the name (str anon "Empty") (byte offset from r14; slot 7) -/
def BI_N_EMPTY : Nat := 8220
/-- H slot: the name (str (str anon "Empty") "rec") (byte offset from r14; slot 8) -/
def BI_N_EMPTY_REC : Nat := 8224
/-- H slot: the name (str anon "False") (byte offset from r14; slot 9) -/
def BI_N_FALSE : Nat := 8228
/-- H slot: the name (str (str anon "False") "rec") (byte offset from r14; slot 10) -/
def BI_N_FALSE_REC : Nat := 8232
/-- H slot: the name (str anon "Quot") (byte offset from r14; slot 11) -/
def BI_N_QUOT : Nat := 8236
/-- H slot: the name (str (str anon "Quot") "mk") (byte offset from r14; slot 12) -/
def BI_N_QUOT_MK : Nat := 8240
/-- H slot: the name (str (str anon "Quot") "lift") (byte offset from r14; slot 13) -/
def BI_N_QUOT_LIFT : Nat := 8244
/-- H slot: the name (str (str anon "Quot") "ind") (byte offset from r14; slot 14) -/
def BI_N_QUOT_IND : Nat := 8248
/-- H slot: the name (str (str anon "Quot") "sound") (byte offset from r14; slot 15) -/
def BI_N_QUOT_SOUND : Nat := 8252
/-- H slot: the name (str anon "String") (byte offset from r14; slot 16) -/
def BI_N_STRING : Nat := 8256
/-- H slot: the name (str (str anon "String") "ofList") (byte offset from r14; slot 17) -/
def BI_N_STRING_OF_LIST : Nat := 8260
/-- H slot: the name (str anon "List") (byte offset from r14; slot 18) -/
def BI_N_LIST : Nat := 8264
/-- H slot: the name (str (str anon "List") "nil") (byte offset from r14; slot 19) -/
def BI_N_LIST_NIL : Nat := 8268
/-- H slot: the name (str (str anon "List") "cons") (byte offset from r14; slot 20) -/
def BI_N_LIST_CONS : Nat := 8272
/-- H slot: the name (str anon "Char") (byte offset from r14; slot 21) -/
def BI_N_CHAR : Nat := 8276
/-- H slot: the name (str (str anon "Char") "ofNat") (byte offset from r14; slot 22) -/
def BI_N_CHAR_OF_NAT : Nat := 8280
/-- H slot: the name (str anon "And") (byte offset from r14; slot 23) -/
def BI_N_AND : Nat := 8284
/-- H slot: the name (str anon "sorryAx") (byte offset from r14; slot 24) -/
def BI_N_SORRY_AX : Nat := 8288
/-- H slot: the name (str (str anon "And") "intro") (byte offset from r14; slot 25) -/
def BI_N_AND_INTRO : Nat := 8292
/-- H slot: the name (str (str anon "And") "rec") (byte offset from r14; slot 26) -/
def BI_N_AND_REC : Nat := 8296
/-- H slot: the name (str (str anon "Nat") "pred") (byte offset from r14; slot 27) -/
def BI_N_NAT_PRED : Nat := 8300
/-- H slot: the name (str (str anon "Nat") "add") (byte offset from r14; slot 28) -/
def BI_N_NAT_ADD : Nat := 8304
/-- H slot: the name (str (str anon "Nat") "sub") (byte offset from r14; slot 29) -/
def BI_N_NAT_SUB : Nat := 8308
/-- H slot: the name (str (str anon "Nat") "mul") (byte offset from r14; slot 30) -/
def BI_N_NAT_MUL : Nat := 8312
/-- H slot: the name (str (str anon "Nat") "pow") (byte offset from r14; slot 31) -/
def BI_N_NAT_POW : Nat := 8316
/-- H slot: the name (str (str anon "Nat") "beq") (byte offset from r14; slot 32) -/
def BI_N_NAT_BEQ : Nat := 8320
/-- H slot: the name (str (str anon "Nat") "ble") (byte offset from r14; slot 33) -/
def BI_N_NAT_BLE : Nat := 8324
/-- H slot: the name (str (str anon "Nat") "div") (byte offset from r14; slot 34) -/
def BI_N_NAT_DIV : Nat := 8328
/-- H slot: the name (str (str anon "Nat") "mod") (byte offset from r14; slot 35) -/
def BI_N_NAT_MOD : Nat := 8332
/-- H slot: the name (str (str anon "Nat") "gcd") (byte offset from r14; slot 36) -/
def BI_N_NAT_GCD : Nat := 8336
/-- H slot: the name (str (str anon "Nat") "land") (byte offset from r14; slot 37) -/
def BI_N_NAT_LAND : Nat := 8340
/-- H slot: the name (str (str anon "Nat") "lor") (byte offset from r14; slot 38) -/
def BI_N_NAT_LOR : Nat := 8344
/-- H slot: the name (str (str anon "Nat") "xor") (byte offset from r14; slot 39) -/
def BI_N_NAT_XOR : Nat := 8348
/-- H slot: the name (str (str anon "Nat") "shiftLeft") (byte offset from r14; slot 40) -/
def BI_N_NAT_SHIFT_LEFT : Nat := 8352
/-- H slot: the name (str (str anon "Nat") "shiftRight") (byte offset from r14; slot 41) -/
def BI_N_NAT_SHIFT_RIGHT : Nat := 8356
/-- H slot: the name (str anon "Bool") (byte offset from r14; slot 42) -/
def BI_N_BOOL : Nat := 8360
/-- H slot: the name (str (str anon "Bool") "true") (byte offset from r14; slot 43) -/
def BI_N_BOOL_TRUE : Nat := 8364
/-- H slot: the name (str (str anon "Bool") "false") (byte offset from r14; slot 44) -/
def BI_N_BOOL_FALSE : Nat := 8368
/-- H slot: the name (str anon "eagerReduce") (byte offset from r14; slot 45) -/
def BI_N_EAGER_REDUCE : Nat := 8372
/-- H slot: the name (str anon "propext") (byte offset from r14; slot 46) -/
def BI_N_PROPEXT : Nat := 8376
/-- H slot: the name (str (str anon "Classical") "choice") (byte offset from r14; slot 47) -/
def BI_N_CHOICE : Nat := 8380
/-- H slot: the name (str anon "Iff") (byte offset from r14; slot 48) -/
def BI_N_IFF : Nat := 8384
/-- H slot: the name (str (str anon "Iff") "intro") (byte offset from r14; slot 49) -/
def BI_N_IFF_INTRO : Nat := 8388
/-- H slot: the name (str (str anon "Iff") "rec") (byte offset from r14; slot 50) -/
def BI_N_IFF_REC : Nat := 8392
/-- H slot: the name (str anon "Nonempty") (byte offset from r14; slot 51) -/
def BI_N_NONEMPTY : Nat := 8396
/-- H slot: the name (str (str anon "Nonempty") "intro") (byte offset from r14; slot 52) -/
def BI_N_NONEMPTY_INTRO : Nat := 8400
/-- H slot: the name (str (str anon "Nonempty") "rec") (byte offset from r14; slot 53) -/
def BI_N_NONEMPTY_REC : Nat := 8404
/-- H slot: the name (str anon "True") (byte offset from r14; slot 54) -/
def BI_N_TRUE : Nat := 8408
/-- H slot: the name (str (str anon "True") "intro") (byte offset from r14; slot 55) -/
def BI_N_TRUE_INTRO : Nat := 8412
/-- H slot: the name (str (str anon "Lean") "trustCompiler") (byte offset from r14; slot 56) -/
def BI_N_TRUST_COMPILER : Nat := 8416
/-- H slot: the name (str (str anon "Lean") "reduceNat") (byte offset from r14; slot 57) -/
def BI_N_REDUCE_NAT : Nat := 8420
/-- H slot: the name (str (str anon "Lean") "reduceBool") (byte offset from r14; slot 58) -/
def BI_N_REDUCE_BOOL : Nat := 8424
/-- H slot: the name (str (str anon "Lean") "ofReduceNat") (byte offset from r14; slot 59) -/
def BI_N_OF_REDUCE_NAT : Nat := 8428
/-- H slot: the name (str (str anon "Lean") "ofReduceBool") (byte offset from r14; slot 60) -/
def BI_N_OF_REDUCE_BOOL : Nat := 8432
/-- H slot: the name (str anon "optParam") (byte offset from r14; slot 61) -/
def BI_N_OPT_PARAM : Nat := 8436
/-- H slot: the name (str anon "autoParam") (byte offset from r14; slot 62) -/
def BI_N_AUTO_PARAM : Nat := 8440
/-- H slot: the name (str anon "outParam") (byte offset from r14; slot 63) -/
def BI_N_OUT_PARAM : Nat := 8444
/-- H slot: the name (str anon "semiOutParam") (byte offset from r14; slot 64) -/
def BI_N_SEMI_OUT_PARAM : Nat := 8448
/-- H slot: the anonymous name (byte offset from r14; slot 65) -/
def BI_ANON : Nat := 8452
/-- H slot: Level.zero (byte offset from r14; slot 66) -/
def BI_LZERO : Nat := 8456
/-- H slot: const Bool.true [] (byte offset from r14; slot 67) -/
def BI_BOOL_TRUE : Nat := 8460
/-- H slot: const Bool.false [] (byte offset from r14; slot 68) -/
def BI_BOOL_FALSE : Nat := 8464
/-- H slot: const Nat [] (byte offset from r14; slot 69) -/
def BI_NAT : Nat := 8468
/-- H slot: const Nat.zero [] (byte offset from r14; slot 70) -/
def BI_NAT_ZERO : Nat := 8472
/-- H slot: const Nat.succ [] (byte offset from r14; slot 71) -/
def BI_NAT_SUCC : Nat := 8476
/-- H slot: Sort 0 (byte offset from r14; slot 72) -/
def BI_PROP : Nat := 8480
/-- H slot: Sort 1 (byte offset from r14; slot 73) -/
def BI_TYPE : Nat := 8484
/-- H slot: pin record of Eq (eqBasis: 3 records) (byte offset from r14; slot 128) -/
def BI_PIN_EQ : Nat := 8704
/-- H slot: pin record of Nat (natBasis: 4 records) (byte offset from r14; slot 224) -/
def BI_PIN_NAT : Nat := 9088
/-- H slot: pin record of Empty (emptyBasis: 2 records) (byte offset from r14; slot 352) -/
def BI_PIN_EMPTY : Nat := 9600
/-- H slot: pin record of False (falseBasis: 2 records) (byte offset from r14; slot 416) -/
def BI_PIN_FALSE : Nat := 9856
/-- H slot: pin record of Quot (quotBasis: 5 records) (byte offset from r14; slot 480) -/
def BI_PIN_QUOT : Nat := 10112
/-- H slot: pin record of quotAOf true (byte offset from r14; slot 640) -/
def BI_PIN_QUOT_LIFTED : Nat := 10752
/-- H slot: pin record of quotSoundAOf true (byte offset from r14; slot 672) -/
def BI_PIN_QUOT_SOUND_LIFTED : Nat := 10880
/-- H slot: pin record of And (andPin: 3 records) (byte offset from r14; slot 704) -/
def BI_PIN_AND : Nat := 11008
/-- H slot: certificate statements of Nat.div (byte offset from r14; slot 800) -/
def BI_CERT_DIV : Nat := 11392
/-- H slot: certificate statements of Nat.mod (byte offset from r14; slot 816) -/
def BI_CERT_MOD : Nat := 11456
/-- H slot: certificate statements of Nat.gcd (byte offset from r14; slot 832) -/
def BI_CERT_GCD : Nat := 11520
/-- H slot: certificate statements of Nat.land (byte offset from r14; slot 848) -/
def BI_CERT_LAND : Nat := 11584
/-- H slot: certificate statements of Nat.lor (byte offset from r14; slot 864) -/
def BI_CERT_LOR : Nat := 11648
/-- H slot: certificate statements of Nat.xor (byte offset from r14; slot 880) -/
def BI_CERT_XOR : Nat := 11712
/-- H slot: certificate statements of Nat.shiftLeft (byte offset from r14; slot 896) -/
def BI_CERT_SHL : Nat := 11776
/-- H slot: certificate statements of Nat.shiftRight (byte offset from r14; slot 912) -/
def BI_CERT_SHR : Nat := 11840
/-- H slot: litShapeOk type pin of Nat.succ: Nat -> Nat (byte offset from r14; slot 74) -/
def BI_TY_NAT_SUCC : Nat := 8488
/-- H slot: litShapeOk type pin of Char.ofNat: Nat -> Char (byte offset from r14; slot 75) -/
def BI_TY_CHAR_OFNAT : Nat := 8492
/-- H slot: litShapeOk type pin of String.ofList: List.{0} Char -> String (byte offset from r14; slot 76) -/
def BI_TY_STRING_OFLIST : Nat := 8496
/-- H slot: litShapeOk type pin of List with level param u (BI_LP_U): Sort (u+1) -> Sort (u+1) (byte offset from r14; slot 77) -/
def BI_TY_LIST : Nat := 8500
/-- H slot: litShapeOk type pin of List.nil with level param u (byte offset from r14; slot 78) -/
def BI_TY_LIST_NIL : Nat := 8504
/-- H slot: litShapeOk type pin of List.cons with level param u (byte offset from r14; slot 79) -/
def BI_TY_LIST_CONS : Nat := 8508
/-- H slot: the name u, the level parameter of BI_TY_LIST, BI_TY_LIST_NIL, BI_TY_LIST_CONS (byte offset from r14; slot 80) -/
def BI_LP_U : Nat := 8512
/-- H slot: (const (str anon "Bool") []) (byte offset from r14; slot 81) -/
def BI_BOOL : Nat := 8516
/-- H slot: (const (str anon "String") []) (byte offset from r14; slot 82) -/
def BI_STRING : Nat := 8520
/-- H slot: (const (str (str anon "String") "ofList") []) (byte offset from r14; slot 83) -/
def BI_STRING_OFLIST : Nat := 8524
/-- H slot: (const (str anon "Char") []) (byte offset from r14; slot 84) -/
def BI_CHAR : Nat := 8528
/-- H slot: (const (str (str anon "Char") "ofNat") []) (byte offset from r14; slot 85) -/
def BI_CHAR_OFNAT : Nat := 8532
/-- H slot: (app (const (str (str anon "List") "nil") [zero]) (const (str anon "Char") [])) (byte offset from r14; slot 86) -/
def BI_LIST_NIL_CHAR : Nat := 8536
/-- H slot: (app (const (str (str anon "List") "cons") [zero]) (const (str anon "Char") [])) (byte offset from r14; slot 87) -/
def BI_LIST_CONS_CHAR : Nat := 8540
/-- H slot: (lam (const (str anon "Nat") []) (bvar 0)) (byte offset from r14; slot 88) -/
def BI_VAL_REDUCE_NAT : Nat := 8544
/-- H slot: (lam (const (str anon "Bool") []) (bvar 0)) (byte offset from r14; slot 89) -/
def BI_VAL_REDUCE_BOOL : Nat := 8548
/-- H slot: (pi (const (str anon "Nat") []) (pi (const (str anon "Nat") []) (const (str anon "Nat") []))) (byte offset from r14; slot 90) -/
def BI_TY_NAT_BIN : Nat := 8552
/-- H slot: (pi (const (str anon "Nat") []) (pi (const (str anon "Nat") []) (const (str anon "Bool") []))) (byte offset from r14; slot 91) -/
def BI_TY_NAT_CMP : Nat := 8556
/-- H slot: (fvar 0 (const (str anon "Nat") [])) (byte offset from r14; slot 92) -/
def BI_CERTVAR_NAT : Nat := 8560
/-- H slot: (fvar 0 (const (str anon "Bool") [])) (byte offset from r14; slot 93) -/
def BI_CERTVAR_BOOL : Nat := 8564
/-- H slot: pin record 21 of (str anon "Iff") (byte offset from r14; slot 1024) -/
def BI_PIN_IFF : Nat := 12288
/-- H slot: pin record 22 of (str (str anon "Iff") "intro") (byte offset from r14; slot 1056) -/
def BI_PIN_IFF_INTRO : Nat := 12416
/-- H slot: pin record 23 of (str (str anon "Iff") "rec") (byte offset from r14; slot 1088) -/
def BI_PIN_IFF_REC : Nat := 12544
/-- H slot: pin record 24 of (str anon "propext") (kind 5: ConstantVal only) (byte offset from r14; slot 1120) -/
def BI_PIN_PROPEXT : Nat := 12672
/-- H slot: pin record 25 of (str anon "Nonempty") (byte offset from r14; slot 1152) -/
def BI_PIN_NONEMPTY : Nat := 12800
/-- H slot: pin record 26 of (str (str anon "Nonempty") "intro") (byte offset from r14; slot 1184) -/
def BI_PIN_NONEMPTY_INTRO : Nat := 12928
/-- H slot: pin record 27 of (str (str anon "Nonempty") "rec") (byte offset from r14; slot 1216) -/
def BI_PIN_NONEMPTY_REC : Nat := 13056
/-- H slot: pin record 28 of (str (str anon "Classical") "choice") (kind 5: ConstantVal only) (byte offset from r14; slot 1248) -/
def BI_PIN_CHOICE : Nat := 13184
/-- H slot: pin record 29 of (str anon "True") (kind 5: ConstantVal only) (byte offset from r14; slot 1280) -/
def BI_PIN_TRUE : Nat := 13312
/-- H slot: pin record 30 of (str (str anon "True") "intro") (kind 5: ConstantVal only) (byte offset from r14; slot 1312) -/
def BI_PIN_TRUE_INTRO : Nat := 13440
/-- H slot: pin record 31 of (str (str anon "Lean") "trustCompiler") (kind 5: ConstantVal only) (byte offset from r14; slot 1344) -/
def BI_PIN_TRUST_COMPILER : Nat := 13568
/-- H slot: pin record 32 of (str anon "Bool") (kind 5: ConstantVal only) (byte offset from r14; slot 1376) -/
def BI_PIN_BOOL : Nat := 13696
/-- H slot: pin record 33 of (str (str anon "Lean") "reduceNat") (kind 5: ConstantVal only) (byte offset from r14; slot 1408) -/
def BI_PIN_REDUCE_NAT : Nat := 13824
/-- H slot: pin record 34 of (str (str anon "Lean") "reduceBool") (kind 5: ConstantVal only) (byte offset from r14; slot 1440) -/
def BI_PIN_REDUCE_BOOL : Nat := 13952
/-- H slot: pin record 35 of (str (str anon "Lean") "ofReduceNat") (kind 5: ConstantVal only) (byte offset from r14; slot 1472) -/
def BI_PIN_OF_REDUCE_NAT : Nat := 14080
/-- H slot: pin record 36 of (str (str anon "Lean") "ofReduceBool") (kind 5: ConstantVal only) (byte offset from r14; slot 1504) -/
def BI_PIN_OF_REDUCE_BOOL : Nat := 14208
/-- H slot: EQN area of (str (str anon "Nat") "pred"): natOpEquations 0 (byte offset from r14; slot 1536) -/
def BI_EQN_PRED : Nat := 14336
/-- H slot: EQN area of (str (str anon "Nat") "add"): natOpEquations 0 (byte offset from r14; slot 1552) -/
def BI_EQN_ADD : Nat := 14400
/-- H slot: EQN area of (str (str anon "Nat") "sub"): natOpEquations 0 (byte offset from r14; slot 1568) -/
def BI_EQN_SUB : Nat := 14464
/-- H slot: EQN area of (str (str anon "Nat") "mul"): natOpEquations 0 (byte offset from r14; slot 1584) -/
def BI_EQN_MUL : Nat := 14528
/-- H slot: EQN area of (str (str anon "Nat") "pow"): natOpEquations 0 (byte offset from r14; slot 1600) -/
def BI_EQN_POW : Nat := 14592
/-- H slot: EQN area of (str (str anon "Nat") "beq"): natOpEquations 0 (byte offset from r14; slot 1616) -/
def BI_EQN_BEQ : Nat := 14656
/-- H slot: EQN area of (str (str anon "Nat") "ble"): natOpEquations 0 (byte offset from r14; slot 1632) -/
def BI_EQN_BLE : Nat := 14720
def PR_BYTES : Nat := 128
def PR_KIND : Nat := 0
def PR_NAME : Nat := 4
def PR_TYPE : Nat := 8
def PR_NLPS : Nat := 12
def PR_LPS : Nat := 16
def PR_F6 : Nat := 24
def PR_F7 : Nat := 28
def PR_F8 : Nat := 32
def PR_F9 : Nat := 36
def PR_RULE0 : Nat := 40
def PR_RULE_BYTES : Nat := 32
def PRR_CTOR : Nat := 0
def PRR_NFIELDS : Nat := 4
def PRR_FIRE : Nat := 8
def PRR_RHS : Nat := 20
def S_EAGER : Nat := 1240
def S_LINE_N : Nat := 1440
def W_ENV : Nat := 274877906944
def C_ENV : Nat := 8589934592
def S_ENV_BASE : Nat := 1248
def S_ENV_TOP : Nat := 1256
def S_ENV_LIMIT : Nat := 1264
def S_ENV_SCAN : Nat := 1272
def CK_AXIOM : Nat := 1
def CK_DEFN : Nat := 2
def CK_THM : Nat := 3
def CK_IND : Nat := 4
def CK_CTOR : Nat := 5
def CK_REC : Nat := 6
def CREC_WORDS : Nat := 6
def CREC_C0 : Nat := 0
def CREC_C1 : Nat := 8
def CREC_C2 : Nat := 16
def CREC_C3 : Nat := 24
def CREC_C4 : Nat := 32
def CREC_C5 : Nat := 40
def CREC_KIND : Nat := 0
def CREC_SIZE : Nat := 4
def CREC_SIZE_SHIFT : Nat := 32
def CREC_HINT_SHIFT : Nat := 8
def CREC_HINT_OPAQUE : Nat := 0
def CREC_HINT_ABBREV : Nat := 1
def CREC_HINT_REGULAR : Nat := 2
def CREC_REC_K : Nat := 256
def CREC_IND_ETA : Nat := 65536
def CREC_IND_NEVERZERO : Nat := 131072
def CREC_IND_FLAGS : Nat := 262144
def CREC_IND_IMPRED : Nat := 524288
def CREC_IND_K : Nat := 1048576
def CREC_IND_PROJ : Nat := 2097152
def CREC_IND_HASETA : Nat := 4194304
def CREC_IND_LARGE : Nat := 8388608
def CREC_NAME : Nat := 8
def CREC_LPS : Nat := 12
def CREC_TYPE : Nat := 16
def CREC_VALUE : Nat := 20
def CREC_INDUCT : Nat := 20
def CREC_HEIGHT : Nat := 24
def CREC_NPARAMS : Nat := 24
def CREC_NIDX : Nat := 28
def CREC_NFIELDS : Nat := 28
def CREC_MAJOR : Nat := 24
def CREC_RULEPREFIX : Nat := 28
def CREC_ALL : Nat := 32
def CREC_CTORS : Nat := 36
def CREC_NRULES : Nat := 32
def CREC_RULES : Nat := 36
def CREC_PROJTAB : Nat := 40
def CREC_RULE_WORDS : Nat := 2
def CREC_RULE_CTOR : Nat := 0
def CREC_RULE_NFIELDS : Nat := 4
def CREC_RULE_RHS : Nat := 8
def CREC_RULE_FIRE : Nat := 12
def CREC_FIRE_NESTED : Nat := 1
def CREC_FIRE_LEVELS : Nat := 2
def CREC_FIRE_NLEV : Nat := 4
def CREC_PT_CTOR : Nat := 0
def CREC_PT_NFIELDS : Nat := 4
def CREC_PT_NPARAMS : Nat := 8
def CREC_PT_BODIES : Nat := 16
def CREC_NAME_LINK : Nat := 16
def CI_OFF_NRULES : Nat := 20
def CI_OFF_RULE0_RHS : Nat := 40
def C_ARENA_WORDS : Nat := 4294967296
def C_INLEN_CLAMP : Nat := 140737488355328
def EL_SH_HOT : Nat := 62
def EL_SH_GEN : Nat := 61
def EL_SH_SIDE : Nat := 60
def EL_SH_PAIR : Nat := 59
def EL_LG_HOT : Nat := 2
def EL_LG_GEN : Nat := 3
def EL_LG_SIDE : Nat := 4
def EL_LG_PAIR : Nat := 5
def EL_LOAD_SHIFT : Nat := 2
def EL_ENV_FIRST : Nat := 8
def EL_WORD_SHIFT : Nat := 3
def OFF_W2_HI : Nat := 20
def KX_WHNF : Nat := 0
def KX_IO : Nat := 1
def KX_WCORE : Nat := 2
def XR_SLOT_WHNF : Nat := 0
def XR_SLOT_IO : Nat := 1
def XR_SLOT_WCORE_E : Nat := 2
def XR_SLOT_WHNF_E : Nat := 3
def XR_SHIFT : Nat := 5
def XR_OFF_W1 : Nat := 8
def XM_SLOT_BYTES : Nat := 8
def XM_SLOT_ALIGN : Int := -8
def PM_SET_ALIGN : Int := -32
def PM_W0_KEY : Nat := 0
def PM_W0_VAL : Nat := 8
def PM_W0_TOWER : Nat := 9
def PM_W1_KEY : Nat := 16
def PM_W1_VAL : Nat := 24
def PM_W1_TOWER : Nat := 25
def PM_TOWER_SHIFT : Nat := 8
def S_OVLREC_BASE : Nat := 1392
def S_OVL_BASE : Nat := 1400
def S_OVLMAP_BASE : Nat := 1448
def C_OVLMAP_MASK : Nat := 2097151
def LC_SIMP_OFF : Nat := 16
def LVL_FUEL : Nat := 10000
def WW_SLOT_BYTES : Nat := 16
def RW_NRES_CLEAR : Int := -1025
def DECL_SUB : Nat := 1
def DECL_NAME : Nat := 8
def DECL_LPS : Nat := 12
def DECL_TYPE : Nat := 16
def DECL_VALUE : Nat := 20
def DECL_W3 : Nat := 24
def CREC_TAIL : Nat := 48
def CREC_RULE_BYTES : Nat := 16
def WM_OFF_FVR : Nat := 7340032
def WM_OFF_MENT : Nat := 1048576
def WM_OFF_NOCC : Nat := 8388608
def WM_OFF_DEPTH : Nat := 9437184
def WM_OFF_RFV : Nat := 10485760
def WM_OFF_RAPP : Nat := 11534336
def IB_FUEL_SLACK : Nat := 1024
def WM_OFF_LEAF : Nat := 12582912
def WM_OFF_ILP : Nat := 14680064
def LEAF_CAP : Nat := 1024
def LEAF_C : Nat := 4096
def LEAF_MODE : Nat := 4104
def LEAF_FOUND : Nat := 4112
def LEAF_FRAME : Nat := 4128
def SH_K : Nat := 0
def SH_NC : Nat := 4
def SH_NR : Nat := 8
def SH_NP : Nat := 12
def SH_ELIM : Nat := 16
def SH_RESSORT : Nat := 20
def SH_BITS : Nat := 24
def SH_LVLS : Nat := 28
def SH_LPS : Nat := 32
def SH_BLOCK : Nat := 40
def SH_MEMBERS : Nat := 48
def SH_CTORS : Nat := 56
def SH_RECS : Nat := 64
def SH_BYTES : Nat := 72
def SHB_LARGE : Nat := 1
def SHB_ISPROP : Nat := 2
def SHB_FLAGS : Nat := 4
def MS_NAME : Nat := 0
def MS_TYPE : Nat := 4
def MS_DTYPE : Nat := 8
def MS_NIDX : Nat := 12
def MS_CTOR0 : Nat := 16
def MS_NCTORS : Nat := 20
def MS_LPS : Nat := 24
def MS_FLAGS : Nat := 32
def MS_BYTES : Nat := 40
def CS_NAME : Nat := 0
def CS_TYPE : Nat := 4
def CS_NF : Nat := 8
def CS_MEMBER : Nat := 12
def CS_LPS : Nat := 16
def CS_BYTES : Nat := 24
def RS_NAME : Nat := 0
def RS_TYPE : Nat := 4
def RS_MI : Nat := 8
def RS_RP : Nat := 12
def RS_TGT : Nat := 16
def RS_NRULES : Nat := 20
def RS_LPS : Nat := 24
def RS_RULES : Nat := 32
def RS_ISK : Nat := 40
def RS_BYTES : Nat := 48
def WM_OFF_TABS : Nat := 13631488
def WM_OFF_SALL : Nat := 15728640
def PEEL_FUEL : Nat := 16777216
def NAT_MAX_SIZE_BYTES : Nat := 134217728
def TMAJ_IND : Nat := 0
def TMAJ_LVLS : Nat := 4
def TMAJ_NPC : Nat := 8
def TMAJ_NIDX : Nat := 12
def TMAJ_MEMBER : Nat := 16
def TMAJ_NPFVS : Nat := 20
def TMAJ_DS : Nat := 24
def TMAJ_CTORS : Nat := 32
def TMAJ_NFS : Nat := 40
def TMAJ_PFVS : Nat := 48
def TMAJ_NCTORS : Nat := 56
def TMAJ_NNFS : Nat := 60
def TMAJ_BYTES : Nat := 64
def TMAJ_NONE : Nat := 4294967295
def CSL_KIND : Nat := 0
def CSL_M : Nat := 4
def CSL_A : Nat := 8
def CSL_B : Nat := 12
def CSL_P : Nat := 16
def CSL_BYTES : Nat := 24
def CSL_MOTIVE : Nat := 0
def CSL_MINOR : Nat := 1
def IH_FIELD : Nat := 0
def IH_CLS : Nat := 4
def IH_BYTES : Nat := 8
def RD_NSLOTS : Nat := 0
def RD_NCLS : Nat := 4
def RD_SLOTS : Nat := 8
def RD_RECCLS : Nat := 16
def RD_MS : Nat := 24
def RD_BYTES : Nat := 32
def CCT_NAME : Nat := 0
def CCT_NF : Nat := 4
def CCT_TYD : Nat := 8
def CCT_TYN : Nat := 12
def CCT_KINDS : Nat := 16
def CCT_BYTES : Nat := 24
def KIND_CLS : Nat := 0
def KIND_TELE : Nat := 4
def KIND_BYTES : Nat := 8
def CCTL_N : Nat := 0
def CCTL_FIRST : Nat := 8
def G_NP : Nat := 0
def G_NCLS : Nat := 4
def G_PARAMS : Nat := 8
def G_MS : Nat := 16
def G_FORMERS : Nat := 24
def G_RD : Nat := 32
def G_CTORS : Nat := 40
def G_ELIM : Nat := 48
def G_NPRE : Nat := 52
def G_PRE : Nat := 56
def G_BYTES : Nat := 64
def OUT_N : Nat := 0
def OUT_FIRST : Nat := 8
def OE_NAME : Nat := 0
def OE_TYPE : Nat := 4
def OE_LPS : Nat := 8
def OE_TMAJ : Nat := 16
def OE_RHSS : Nat := 24
def OE_BYTES : Nat := 32
def OE_LOG : Nat := 5
def TMAJ_LOG : Nat := 6
def CREC_FIRE_LV0 : Nat := 8
def CI_OFF_NAME : Nat := 8
def BH_BYTES : Nat := 8
def LPL_N : Nat := 0
def LPL_FIRST : Nat := 4
def CVG_NAME : Nat := 0
def CVG_TYPE : Nat := 4
def CVG_LPS : Nat := 8
def CVG_BYTES : Nat := 16
def FMK_HOLE : Nat := 0
def FMK_KEY : Nat := 1
def FMK_ERASE : Nat := 2
def FMK_CANON : Nat := 3
def FM_KIND : Nat := 0
def FM_A1 : Nat := 8
def FM_A2 : Nat := 16
def FM_A3 : Nat := 24
def FM_A4 : Nat := 32
def FM_BYTES : Nat := 40
def NC_K : Nat := 0
def NC_NP : Nat := 4
def NC_NAMES : Nat := 8
def NC_LPS : Nat := 16
def NC_NLPS : Nat := 24
def NC_PARAMS : Nat := 32
def NC_NIDXS : Nat := 40
def NC_FORMERS : Nat := 48
def NC_SORT : Nat := 56
def NC_LVLS : Nat := 60
def NC_BOUND : Nat := 64
def NC_HOLES : Nat := 72
def NC_PROG0 : Nat := 80
def NC_KEYS : Nat := 88
def NC_ACTIVE : Nat := 96
def NC_NFS : Nat := 104
def NC_NNFS : Nat := 112
def NC_KFLAT : Nat := 120
def NC_BYTES : Nat := 128
def PG_LEN : Nat := 0
def PG_HOLES : Nat := 8
def PH_CNAME : Nat := 0
def PH_LVLS : Nat := 4
def PH_DS : Nat := 8
def PH_NDS : Nat := 16
def PH_BASE : Nat := 24
def PH_NIDX : Nat := 28
def PH_BYTES : Nat := 32
def PH_SHIFT : Nat := 5
def IHP_XS : Nat := 0
def IHP_IDX : Nat := 8
def IHP_NIDX : Nat := 16
def IHP_BYTES : Nat := 24
def NFS_NEXT : Nat := 0
def NFS_CTOR : Nat := 8
def NFS_LVLS : Nat := 12
def NFS_DS : Nat := 16
def NFS_NDS : Nat := 24
def NFS_TY : Nat := 32
def NFS_BYTES : Nat := 40
def ID_C0 : Nat := 0
def ID_NAME : Nat := 8
def ID_TYPE : Nat := 12
def ID_LPS : Nat := 16
def ID_C3 : Nat := 24
def ID_D4 : Nat := 32
def ID_D5 : Nat := 40
def ID_D6 : Nat := 48
def ID_D7 : Nat := 56
def ID_BYTES : Nat := 64
def KEY_CNAME : Nat := 0
def KEY_LVLS : Nat := 4
def KEY_DS : Nat := 8
def KEY_NDS : Nat := 16
def KEY_NPC : Nat := 20
def KEY_BYTES : Nat := 24
def SEEDS_N : Nat := 0
def SEEDS_FIRST : Nat := 8
def CX_P : Nat := 0
def CX_FT : Nat := 8
def CX_NCLS : Nat := 16
def CX_NF : Nat := 20
def CX_MS : Nat := 24
def CX_FVS : Nat := 32
def CX_ES : Nat := 40
def CX_NES : Nat := 48
def CX_KINDS : Nat := 56
def CX_BYTES : Nat := 64
def IBP_P : Nat := 0
def IBP_RD : Nat := 8
def IBP_PARAMS : Nat := 16
def IBP_TBL : Nat := 24
def IBP_NTBL : Nat := 32
def IBP_KFLAT : Nat := 40
def IBP_NCTX : Nat := 48
def IBP_BYTES : Nat := 56
def MAX_UNGUARDED : Nat := 336
def CI_RULE_WORDS : Nat := 2
def GRP_N : Nat := 0
def GRP_FIRST : Nat := 8
def GE_NAME : Nat := 0
def GE_TY : Nat := 4
def GE_BYTES : Nat := 8
def NO_CLOSED : Nat := 0
def NO_NF : Nat := 4
def NO_KINDS : Nat := 8
def NO_BYTES : Nat := 16
def NK_ORD : Nat := 0
def NK_REC : Nat := 1
def NK_REFL : Nat := 2
def NK_PROG : Nat := 3
def NK_NESTED : Nat := 4
def NK_SHIFT : Nat := 8
def KC_NEXT : Nat := 0
def KC_KEY : Nat := 8
def KC_BYTES : Nat := 32
def CIF_ALL : Nat := 16128
def CI_BYTES : Nat := 32
def CI_RULE_BYTES : Nat := 16
def FR_CTX : Nat := 0
def FR_PROG : Nat := 8
def FR_HI : Nat := 16
def FR_US : Nat := 24
def FR_DS : Nat := 32
def FR_NDS : Nat := 40
def FR_NAMES : Nat := 48
def FR_NNAMES : Nat := 56
def FR_HOLES : Nat := 64
def FR_FUEL : Nat := 72
def FR_ROOT : Nat := 80
def FR_FM : Nat := 88
def FR_BYTES : Nat := 128
def SH_WORDS : Nat := 9
def CTS_N : Nat := 0
def CTS_FIRST : Nat := 8
def TQ_P : Nat := 0
def TQ_FIRST : Nat := 8
/-- B, the arena's base address: cl_check loads r15 from this after entry_layout returns (rev 1: the immediate W' + W_ARENA). ENTRY (entry_layout): W' + W_ARENA (full map) or W' + W_ARENA_SM (small map) -/
def S_ARENA_B : Nat := 2144
/-- X-record indices allowed: a new X-record needs S_XREC_TOP < this (kr_x_put; rev 1: the immediate C_XREC). ENTRY (entry_layout): C_XREC or C_XREC_SM -/
def S_XREC_LIMIT : Nat := 2152
/-- bytes of HOISTIX at S_HOISTIX_BASE (pr_hoist's room; rev 1: the immediate C_HOISTIX). ENTRY (entry_layout): C_HOISTIX or C_HOISTIX_SM -/
def S_HOISTIX_BYTES : Nat := 2160
/-- bytes of each parser buffer TAIL, INDBUF, RULEBUF, LISTBUF (fr_parse's line test; rev 1: the immediate C_PBUF). ENTRY (entry_layout): C_PBUF or C_PBUF_SM -/
def S_PBUF_BYTES : Nat := 2168
/-- bytes of STRBUF (ps_str's tests; rev 1: the immediate C_STRBUF). ENTRY (entry_layout): C_STRBUF or C_STRBUF_SM -/
def S_STRBUF_BYTES : Nat := 2176
/-- 1 iff entry_layout laid out the small map; 0 = the full map (cap_tiers and drv_fold's boundary test read it). ENTRY (entry_layout): 0 or 1 -/
def S_SMALL : Nat := 2184
/-- least L (bytes past W') for the small map: below it entry_layout answers NO_CLAIM (cl_exhausted); at or above W_END the full map -/
def W_SMALL_MIN : Nat := 10737418240
/-- small map: TAIL (320 MiB) -/
def W_TAIL_SM : Nat := 335544320
/-- small map: INDBUF (352 MiB) -/
def W_INDBUF_SM : Nat := 369098752
/-- small map: RULEBUF (384 MiB) -/
def W_RULEBUF_SM : Nat := 402653184
/-- small map: LISTBUF (416 MiB) -/
def W_LISTBUF_SM : Nat := 436207616
/-- small map: bytes of each parser buffer -/
def C_PBUF_SM : Nat := 33554432
/-- small map: STRBUF (448 MiB) -/
def W_STRBUF_SM : Nat := 469762048
/-- small map: STRBUF bytes (32 MiB) -/
def C_STRBUF_SM : Nat := 33554432
/-- small map: ORD (480 MiB) -/
def W_ORD_SM : Nat := 503316480
/-- small map: ORD bytes (16 MiB) -/
def C_ORD_SM : Nat := 16777216
/-- small map: RULET (512 MiB; 2^20 slots of 16 B) -/
def W_RULET_SM : Nat := 536870912
/-- small map: LEQV (528 MiB) -/
def W_LEQV_SM : Nat := 553648128
/-- small map: INST (544 MiB) -/
def W_INST_SM : Nat := 570425344
/-- small map: WALK (560 MiB; 16 kinds x C_WALK_BYTES) -/
def W_WALK_SM : Nat := 587202560
/-- small map: RULET, LEQV, INST largest (2^20 slots, 16 MiB each) -/
def C_SIDE_MAXLOG_SM : Nat := 20
/-- small map: explicit stacks (576 MiB) -/
def W_XSTK_SM : Nat := 603979776
def C_XSTK_SM : Nat := 134217728
/-- small map: DECL (704 MiB) -/
def W_DECL_SM : Nat := 738197504
def C_DECL_SM : Nat := 4194304
/-- small map: BLOCK (832 MiB) -/
def W_BLOCK_SM : Nat := 872415232
/-- small map: BLOCK words (4 M = 32 MiB) -/
def C_BLOCK_SM : Nat := 4194304
/-- small map: ORDER (864 MiB; C_DECL_SM u32 entries = 16 MiB) -/
def W_ORDER_SM : Nat := 905969664
/-- small map: ENV (880 MiB) -/
def W_ENV_SM : Nat := 922746880
def C_ENV_SM : Nat := 134217728
/-- small map: IB (1008 MiB) -/
def W_IB_SM : Nat := 1056964608
/-- small map: IB bytes -/
def C_IB_SM : Nat := 16777216
/-- small map: the call stack's top (2 GiB; W_STACK_LO stays 1 GiB) -/
def W_STACK_HI_SM : Nat := 2147483648
/-- small map: limb space (2 GiB) -/
def W_LIMB_SM : Nat := 2147483648
def C_LIMB_SM : Nat := 536871424
/-- small map: PAIR (2.5625 GiB) -/
def W_PAIR_SM : Nat := 2751463424
/-- small map: PAIR largest (2^23 sets = 256 MiB) -/
def C_PAIR_MAXLOG_SM : Nat := 23
/-- small map: XMAP (2.8125 GiB) -/
def W_XMAP_SM : Nat := 3019898880
/-- small map: XMAP largest (2^24 slots = 128 MiB; limit 2^23 X-records) -/
def C_XMAP_MAXLOG_SM : Nat := 24
def W_XREC_SM : Nat := 6509559808
/-- small map: X-record indices (2^23 records of 32 B = 256 MiB; index 0 = none) -/
def C_XREC_SM : Nat := 8388608
/-- small map: LOCAL memo T15 (2.9375 GiB, the X-records' rev-1 small place): at most 2^C_LOCAL_MAXLOG sets of 32 B = 128 MiB, up to W_TLAM_SM -/
def W_LOCAL_SM : Nat := 3154116608
/-- small map: LBV (6.3125 GiB): C_LBV_BYTES, up to W_ARENA_SM -/
def W_LBV_SM : Nat := 6777995264
/-- LBV bytes (2^22 slots of 16 B = 64 MiB; LBV_IDX_SHIFT 38 gives 26 bits of offset): cap_zero_side empties LBV at every flush -/
def C_LBV_BYTES : Nat := 67108864
/-- small map: T_LAM (3.0625 GiB) -/
def W_TLAM_SM : Nat := 3288334336
/-- small map: T_PI (3.3125 GiB) -/
def W_TPI_SM : Nat := 3556769792
/-- small map: T_GEN (3.5625 GiB) -/
def W_TGEN_SM : Nat := 3825205248
/-- small map: T_APP (4.0625 GiB) -/
def W_TAPP_SM : Nat := 4362076160
/-- small map: T_APP largest (2^29 slots of 4 B = 2 GiB) -/
def C_TAPP_MAXLOG_SM : Nat := 29
/-- small map: T_LAM largest (2^26 slots of 4 B) -/
def C_TLAM_MAXLOG_SM : Nat := 26
/-- small map: T_PI largest (2^26 slots of 4 B) -/
def C_TPI_MAXLOG_SM : Nat := 26
/-- small map: T_GEN largest (2^26 slots of 8 B) -/
def C_TGEN_MAXLOG_SM : Nat := 26
/-- small map: the node arena to the region's end -/
def W_ARENA_SM : Nat := 6845104128
/-- small map: entries per id map (2^27; the three maps lie at the arena's top end during the parse) -/
def C_IDMAP_SM : Nat := 134217728
/-- small map: HOISTIX bytes (256 MiB = 64 B per C_DECL_SM record, as rev 1), at the arena's top end during pr_prepare -/
def C_HOISTIX_SM : Nat := 268435456
def C_PROMO_Z : Nat := 33554432
/-- A, the arena's words in the chosen map (the arena is handles [0, A)): cap_tiers sets S_ARENA_LIMIT to it after the parse. ENTRY (entry_layout): C_ARENA_WORDS (full map) or min((L - W_ARENA_SM) >> 3, C_ARENA_WORDS) (small map; handles are u32) -/
def S_ARENA_END : Nat := 2192
def C_SCR_MARK_CAP : Nat := 1099511627776
def S_LOCAL_BASE : Nat := 1480
def C_LOCAL_DIVLOG : Nat := 8
def C_LOCAL_MINLOG : Nat := 12
def C_LOCAL_MAXLOG : Nat := 22
def LM_SET_ALIGN : Int := -32
def LM_W0_KEY : Nat := 0
def LM_W0_VAL : Nat := 8
def LM_W1_KEY : Nat := 16
def LM_W1_VAL : Nat := 24
def LM_SID_SHIFT : Nat := 32
def LM_GEN_SHIFT : Nat := 35
def LM_GEN_LIMIT : Nat := 268435456
def LM_SID_INFER : Nat := 6
def LM_SID_WCORE : Nat := 7
def KX_INFER : Nat := 3
def XR_SLOT_INFER_E : Nat := 4
def XR_SLOT_IO_E : Nat := 5
def XR_OFF_W2 : Nat := 16
def XR_OFF_W3 : Nat := 24
def S_LBV_BASE : Nat := 1488
def W_LBV : Nat := 10619977728
def LBV_IDX_SHIFT : Nat := 38

end ConLecheX86.Model.Layout
