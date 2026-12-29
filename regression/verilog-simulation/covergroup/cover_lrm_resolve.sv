// Covergroups: the example of 19.5.7 (value resolution).  The values of
// bins are cast to the type of the coverpoint; a value that the type
// does not have is dropped with a warning (cover_lrm_resolve.stderr).
module top;
  bit clk;
  bit [2:0] p1;         // type expresses values in the range 0 to 7
  bit signed [2:0] p2;  // type expresses values in the range -4 to 3
  covergroup g1 @(posedge clk);
    coverpoint p1 {
      bins b1 = { 1, [2:5], [6:10] };   // as { 1, [2:5], [6:7] }
      bins b2 = { -1, [1:10], 15 };     // as { [1:7] }
    }
    coverpoint p2 {
      bins b3 = {1, [2:5], [6:10] };    // as { 1, [2:3] }
      bins b4 = { -1, [1:10], 15 };     // as { -1, [1:3] }
    }
  endgroup

  // 19.5.7 b): an unsigned value of bins is compared as an unsigned
  // number: 3'b111 is the value -1 of a signed coverpoint of 3 bits
  // (no warning); 4'b1000 is not a value of the type.  An enum value is
  // a value of the base type of the enum.
  typedef enum bit [2:0] {A = 1, B = 6} e_t;
  e_t e;
  covergroup g2 @(posedge clk);
    cu : coverpoint p2 {
      bins m1 = { 3'b111 };
      bins none = { 4'b1000 };          // no value: not a bin
      bins hi[] = { [3'd2 : 3'd5] };    // 2, 3, 3'b100 = -4, 3'b101 = -3
    }
    ce : coverpoint e {
      bins a = { A, 2 };                // 2 is not a name of the enum
      bins b = { B };
    }
  endgroup

  g1 c1 = new;
  g2 c2 = new;

  task automatic put(bit [2:0] x);
    p1 = x; p2 = x; e = e_t'(x);
    #1 clk = 1; #1 clk = 0;
  endtask

  initial begin
    // p1 = 0: no bin.  p1 = 1: b1 and b2.  p1 = 6, 7: b1 and b2.
    // p2 = -4 (3'b100): no bin of g1; hi[-4].  p2 = -1 (3'b111): b4, m1.
    // p2 = 3: b3 and b4, hi[3].  p2 = 1: b3, b4.
    // e = 2: a.  e = 6: b.
    put(0); put(1); put(6); put(7); put(4); put(3); put(2);
  end
endmodule
