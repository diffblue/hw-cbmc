// Streaming concatenations (11.4.14): << with a slice size given by a
// constant, a number and a type, where the slice size does not divide the
// stream (the blocks are taken from the right, as in the examples of
// 11.4.14.2), >> with a slice size, packing into and from queues and
// unpacked arrays, unpacking into several targets and into a queue that
// takes the rest of the stream (11.4.14.3).
module tb;
  localparam int K = 3;
  typedef struct packed { logic [3:0] a; logic [7:0] b; } s_t;
  logic [11:0] v, w;
  logic [7:0] x, y;
  logic [3:0] n1, n2;
  byte bq [$];
  byte ba [3];
  int iq [$];
  s_t s;
  int k;
  initial begin
    v = 12'b1100_1010_0001;
    w = {<< {v}};         $display("%b", w);
    w = {<< K {v}};       $display("%b", w);
    w = {<< 6 {v}};       $display("%b", w);
    w = {>> 5 {v}};       $display("%b", w);
    x = 8'h12; y = 8'h34;
    w = {<< byte {x, y[3:0]}}; $display("%h", w);
    iq = {<< int {64'h0000000100000002}};
    $display("%0d %0d %0d", iq.size(), iq[0], iq[1]);
    ba = {<< 8 {24'h414243}};
    $display("%s%s%s", ba[0], ba[1], ba[2]);
    bq = {>> byte {ba}};
    $display("%0d %h %h", bq.size(), bq[0], bq[2]);
    s = {<< 4 {12'habc}};
    $display("%h %h", s.a, s.b);
    {<< 4 {n1, n2}} = 8'h5c;
    $display("%h %h", n1, n2);
    {>> {n1, bq}} = 20'h12345;
    $display("%h %0d %h %h", n1, bq.size(), bq[0], bq[1]);
    {<< byte {iq}} = 32'h11223344;
    $display("%0d %h", iq.size(), iq[0]);
  end
endmodule
