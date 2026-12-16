Theory x86X87Image
Ancestors binary80 byte list words

Datatype:
  x87_image_format = X87Env16 | X87Env32 | X87Fx32 | X87Fx64
End

Datatype:
  x87_pointers = <| ip : word64; dp : word64; opcode : word11 |>
End

Datatype:
  x87_image_env = <|
    control : word16;
    status : word16;
    tag_word : word16;
    pointers : x87_pointers;
    selectors : word16 # word16
  |>
End

Definition x87_image_num_def:
  x87_image_num n offset bytes = num_of_bytes (TAKE n (DROP offset bytes))
End

Definition x87_env_length_def:
  x87_env_length short = if short then 14n else 28
End

Definition x87_full_tag_def:
  x87_full_tag empty (v:80 word) =
    if empty then 3w
    else if f80_class v = B80Zero then 1w
    else if f80_class v = B80Normal then 0w
    else 2w : word16
End

Definition x87_abridge_tags_def:
  x87_abridge_tags 0 v = 0w : word8 ∧
  x87_abridge_tags (SUC n) (v:word16) =
    (x87_abridge_tags n (v >>> 2) << 1) || if v && 3w = 3w then 0w else 1w
End

Definition x87_encode_env_def:
  x87_encode_env format env =
    let (cs, ds) = env.selectors;
        fcw = w2n env.control; fsw = w2n env.status; tags = w2n env.tag_word;
        ip = w2n env.pointers.ip; dp = w2n env.pointers.dp; op = w2n env.pointers.opcode
    in
    case format of
      X87Env16 =>
        bytes_of_num 2 fcw ++ bytes_of_num 2 fsw ++ bytes_of_num 2 tags ++
        bytes_of_num 2 ip ++ bytes_of_num 2 (w2n cs) ++
        bytes_of_num 2 dp ++ bytes_of_num 2 (w2n ds)
    | X87Env32 =>
        bytes_of_num 4 (0xFFFF0000 + fcw) ++ bytes_of_num 4 (0xFFFF0000 + fsw) ++
        bytes_of_num 4 (0xFFFF0000 + tags) ++ bytes_of_num 4 ip ++
        bytes_of_num 2 (w2n cs) ++ bytes_of_num 2 op ++ bytes_of_num 4 dp ++
        bytes_of_num 4 (0xFFFF0000 + w2n ds)
    | X87Fx32 =>
        bytes_of_num 2 fcw ++ bytes_of_num 2 fsw ++ bytes_of_num 2 tags ++
        bytes_of_num 2 op ++ bytes_of_num 4 ip ++ bytes_of_num 4 (w2n cs) ++
        bytes_of_num 4 dp ++ bytes_of_num 4 (w2n ds)
    | X87Fx64 =>
        bytes_of_num 2 fcw ++ bytes_of_num 2 fsw ++ bytes_of_num 2 tags ++
        bytes_of_num 2 op ++ bytes_of_num 8 ip ++ bytes_of_num 8 dp
End

Definition x87_decode_env_def:
  x87_decode_env format bs =
    case format of
      X87Env16 => <| control := n2w (x87_image_num 2 0 bs); status := n2w (x87_image_num 2 2 bs);
                    tag_word := n2w (x87_image_num 2 4 bs);
                    pointers := <| ip := n2w (x87_image_num 2 6 bs);
                                   dp := n2w (x87_image_num 2 10 bs); opcode := 0w |>;
                   selectors := (n2w (x87_image_num 2 8 bs), n2w (x87_image_num 2 12 bs)) |>
    | X87Env32 => <| control := n2w (x87_image_num 2 0 bs); status := n2w (x87_image_num 2 4 bs);
                    tag_word := n2w (x87_image_num 2 8 bs);
                    pointers := <| ip := n2w (x87_image_num 4 12 bs);
                                   dp := n2w (x87_image_num 4 20 bs); opcode := n2w (x87_image_num 2 18 bs) |>;
                   selectors := (n2w (x87_image_num 2 16 bs), n2w (x87_image_num 2 24 bs)) |>
    | X87Fx32 => <| control := n2w (x87_image_num 2 0 bs); status := n2w (x87_image_num 2 2 bs);
                   tag_word := n2w (x87_image_num 1 4 bs);
                   pointers := <| ip := n2w (x87_image_num 4 8 bs);
                                  dp := n2w (x87_image_num 4 16 bs); opcode := n2w (x87_image_num 2 6 bs) |>;
                   selectors := (n2w (x87_image_num 2 12 bs), n2w (x87_image_num 2 20 bs)) |>
    | X87Fx64 => <| control := n2w (x87_image_num 2 0 bs); status := n2w (x87_image_num 2 2 bs);
                   tag_word := n2w (x87_image_num 1 4 bs);
                   pointers := <| ip := n2w (x87_image_num 8 8 bs);
                                  dp := n2w (x87_image_num 8 16 bs); opcode := n2w (x87_image_num 2 6 bs) |>;
                   selectors := (0w, 0w) |>
End
