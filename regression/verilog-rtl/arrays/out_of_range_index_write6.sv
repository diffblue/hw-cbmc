module main(
  input clk,
  input [1:0] d1, input [1:0] d2,
  input [1:0] ia1, input [1:0] ia2, input [2:0] ib, input signed [2:0] ic,
  input [3:0] ie, input [2:0] if1, input [2:0] if2, input [2:0] ig,
  input signed [2:0] ih);

  // Writes with a variable index to unpacked arrays, compared with a
  // reference that writes each element with a constant index. Per
  // 1800-2017 7.4.6, a write with an index outside of the declared range
  // performs no operation.

  // The internal index has a value that no element has.
  reg [1:0] a [3:1], ra [3:1]; // 0 is out of range, written twice
  reg [1:0] b [1:3], rb [1:3]; // 3-bit index, truncated to 2 bits
  reg [1:0] c [0:2], rc [0:2]; // signed index
  reg [1:0] e [4:7], re [4:7]; // offset 4

  // Every value of the internal index is the index of an element.
  reg [1:0] f [0:3], rf [0:3]; // 3-bit index, written twice
  reg [1:0] g [3:0], rg [3:0]; // descending
  reg [1:0] h [0:3], rh [0:3]; // signed index

  initial begin
    for(int i = 1; i <= 3; i++) begin a[i] = 0; ra[i] = 0; end
    for(int i = 1; i <= 3; i++) begin b[i] = 0; rb[i] = 0; end
    for(int i = 0; i <= 2; i++) begin c[i] = 0; rc[i] = 0; end
    for(int i = 4; i <= 7; i++) begin e[i] = 0; re[i] = 0; end
    for(int i = 0; i <= 3; i++) begin f[i] = 0; rf[i] = 0; end
    for(int i = 0; i <= 3; i++) begin g[i] = 0; rg[i] = 0; end
    for(int i = 0; i <= 3; i++) begin h[i] = 0; rh[i] = 0; end
  end

  always @(posedge clk) begin
    a[ia1] = d1;
    a[ia2] = d2;
    b[ib] <= d1;
    c[ic] <= d1;
    e[ie] <= d1;
    f[if1] <= d1;
    f[if2] <= d2;
    g[ig] <= d1;
    h[ih] <= d1;

    for(int i = 1; i <= 3; i++) if(ia1 == i) ra[i] = d1;
    for(int i = 1; i <= 3; i++) if(ia2 == i) ra[i] = d2;
    for(int i = 1; i <= 3; i++) if(ib == i) rb[i] <= d1;
    for(int i = 0; i <= 2; i++) if(ic == i) rc[i] <= d1;
    for(int i = 4; i <= 7; i++) if(ie == i) re[i] <= d1;
    for(int i = 0; i <= 3; i++) if(if1 == i) rf[i] <= d1;
    for(int i = 0; i <= 3; i++) if(if2 == i) rf[i] <= d2;
    for(int i = 0; i <= 3; i++) if(ig == i) rg[i] <= d1;
    for(int i = 0; i <= 3; i++) if(ih == i) rh[i] <= d1;
  end

  pa: assert property (@(posedge clk) a == ra);
  pb: assert property (@(posedge clk) b == rb);
  pc: assert property (@(posedge clk) c == rc);
  pe: assert property (@(posedge clk) e == re);
  pf: assert property (@(posedge clk) f == rf);
  pg: assert property (@(posedge clk) g == rg);
  ph: assert property (@(posedge clk) h == rh);

endmodule
