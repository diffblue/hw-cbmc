module main;

  // Assignments to a bit-select, a part-select and an indexed part-select in a
  // constant function (1800-2017 11.5.1, 13.4.3).
  function automatic logic [7:0] bit_select();
    logic [7:0] v;
    v = 0;
    v[2] = 1;
    bit_select = v;
  endfunction

  function automatic logic [7:0] part_select();
    logic [7:0] v;
    v = 8'h0f;
    v[7:4] = 4'ha;
    part_select = v;
  endfunction

  function automatic logic [11:0] indexed_part_select();
    logic [11:0] v;
    int i;
    v = 0;
    for(i = 0; i < 3; i = i + 1)
      v[i * 4 +: 4] = i + 1;
    indexed_part_select = v;
  endfunction

  localparam P0 = bit_select();
  localparam P1 = part_select();
  localparam P2 = indexed_part_select();

  p0: assert final (P0 == 8'h04);
  p1: assert final (P1 == 8'haf);
  p2: assert final (P2 == 12'h321);

  // the assignments are not ignored
  p3: assert final (P0 == 0);
  p4: assert final (P1 == 8'h0f);

endmodule
