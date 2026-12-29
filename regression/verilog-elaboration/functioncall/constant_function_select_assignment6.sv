module main;

  // Reads of the bits that have been assigned already, whereas others are
  // still x (1800-2017 11.5.1).
  function automatic logic [7:0] bin(input logic [7:0] g);
    logic [7:0] v;
    int i;
    v[7] = g[7];
    for(i = 6; i >= 0; i = i - 1)
      v[i] = v[i + 1] ^ g[i];
    bin = v;
  endfunction

  function automatic logic [7:0] dup(input logic [3:0] g);
    logic [7:0] v;
    v[3:0] = g;
    v[7:4] = v[3:0];
    dup = v;
  endfunction

  function automatic logic [7:0] dup2(input logic [3:0] g);
    logic [7:0] v;
    int i;
    i = 0;
    v[i +: 4] = g;
    v[i + 4 +: 4] = v[i +: 4];
    dup2 = v;
  endfunction

  localparam P0 = bin(8'b11000101);
  localparam P1 = dup(5);
  localparam P2 = dup2(6);

  p0: assert final (P0 == 8'b10000110);
  p1: assert final (P1 == 8'h55);
  p2: assert final (P2 == 8'h66);
  p3: assert final (P1 == 8'h05);

endmodule
