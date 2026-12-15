Theory x86Sha
Ancestors words

Datatype:
  sha_op = SHA1NEXTE | SHA1MSG1 | SHA1MSG2 | SHA1RNDS4
         | SHA256MSG1 | SHA256MSG2 | SHA256RNDS2
End

Definition sha_dword_def:
  sha_dword i (x:word128) : word32 = w2w (x >>> (32 * i))
End

Definition sha_dwords_def:
  sha_dwords (a:word32) (b:word32) (c:word32) (d:word32) : word128 =
    ((d @@ c) : word64) @@ ((b @@ a) : word64)
End

Definition sha_choose_def:
  sha_choose (x:word32) y z = (x && y) ?? (¬x && z)
End

Definition sha_majority_def:
  sha_majority (x:word32) y z = (x && y) ?? (x && z) ?? (y && z)
End

Definition sha1_round_def:
  sha1_round (phase:word2) w (a,b,c,d,e) =
    let f = if phase = 0w then sha_choose b c d
            else if phase = 2w then sha_majority b c d
            else b ?? c ?? d;
        k = if phase = 0w then 0x5A827999w
            else if phase = 1w then 0x6ED9EBA1w
            else if phase = 2w then 0x8F1BBCDCw else 0xCA62C1D6w
    in ((a #<< 5) + f + e + w + k, a, b #<< 30, c, d)
End

Definition sha1_rounds_def:
  sha1_rounds phase x y =
    let s = (sha_dword 3 x, sha_dword 2 x, sha_dword 1 x, sha_dword 0 x, 0w);
        s1 = sha1_round phase (sha_dword 3 y) s;
        s2 = sha1_round phase (sha_dword 2 y) s1;
        s3 = sha1_round phase (sha_dword 1 y) s2;
        (a,b,c,d,_) = sha1_round phase (sha_dword 0 y) s3
    in sha_dwords d c b a
End

Definition sha256_sigma0_def:
  sha256_sigma0 (x:word32) = (x #>> 7) ?? (x #>> 18) ?? (x >>> 3)
End

Definition sha256_sigma1_def:
  sha256_sigma1 (x:word32) = (x #>> 17) ?? (x #>> 19) ?? (x >>> 10)
End

Definition sha256_round_def:
  sha256_round w (a,b,c,d,e,f,g,h) =
    let t1 = h + ((e #>> 6) ?? (e #>> 11) ?? (e #>> 25)) + sha_choose e f g + w;
        t2 = ((a #>> 2) ?? (a #>> 13) ?? (a #>> 22)) + sha_majority a b c
    in (t1 + t2,a,b,c,t1 + d,e,f,g)
End

Definition sha256_rounds_def:
  sha256_rounds x y wk =
    let s = (sha_dword 3 y, sha_dword 2 y, sha_dword 3 x, sha_dword 2 x,
             sha_dword 1 y, sha_dword 0 y, sha_dword 1 x, sha_dword 0 x);
        s1 = sha256_round (sha_dword 0 wk) s;
        (a,b,_,_,e,f,_,_) = sha256_round (sha_dword 1 wk) s1
    in sha_dwords f e b a
End

Definition sha_result_def:
  sha_result SHA1NEXTE x y wk (imm:word8) =
    sha_dwords (sha_dword 0 y) (sha_dword 1 y) (sha_dword 2 y)
               (sha_dword 3 y + (sha_dword 3 x #<< 30)) ∧
  sha_result SHA1MSG1 x y wk imm =
    sha_dwords (sha_dword 0 x ?? sha_dword 2 y)
               (sha_dword 1 x ?? sha_dword 3 y)
               (sha_dword 2 x ?? sha_dword 0 x)
               (sha_dword 3 x ?? sha_dword 1 x) ∧
  sha_result SHA1MSG2 x y wk imm =
    (let a = (sha_dword 3 x ?? sha_dword 2 y) #<< 1;
         b = (sha_dword 2 x ?? sha_dword 1 y) #<< 1;
         c = (sha_dword 1 x ?? sha_dword 0 y) #<< 1;
         d = (sha_dword 0 x ?? a) #<< 1
     in sha_dwords d c b a) ∧
  sha_result SHA1RNDS4 x y wk imm = sha1_rounds (w2w imm) x y ∧
  sha_result SHA256MSG1 x y wk imm =
    sha_dwords (sha_dword 0 x + sha256_sigma0 (sha_dword 1 x))
               (sha_dword 1 x + sha256_sigma0 (sha_dword 2 x))
               (sha_dword 2 x + sha256_sigma0 (sha_dword 3 x))
               (sha_dword 3 x + sha256_sigma0 (sha_dword 0 y)) ∧
  sha_result SHA256MSG2 x y wk imm =
    (let a = sha_dword 0 x + sha256_sigma1 (sha_dword 2 y);
         b = sha_dword 1 x + sha256_sigma1 (sha_dword 3 y);
         c = sha_dword 2 x + sha256_sigma1 a;
         d = sha_dword 3 x + sha256_sigma1 b
     in sha_dwords a b c d) ∧
  sha_result SHA256RNDS2 x y wk imm = sha256_rounds x y wk
End
