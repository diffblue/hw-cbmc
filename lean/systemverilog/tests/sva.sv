// Concurrent assertions, sequences and properties (Clause 16)
module sva_demo(input logic clk, rst, req, ack, input logic [3:0] data);
  default clocking @(posedge clk); endclocking
  default disable iff (rst);

  sequence handshake(a, b, int n = 2);
    a ##[1:n] b;
  endsequence

  property no_ack_without_req;
    @(posedge clk) disable iff (rst) ack |-> $past(req);
  endproperty

  property bounded(s, int max);
    s |=> ##[0:max] ack;
  endproperty

  a1: assert property (no_ack_without_req);
  a2: assert property (req |-> handshake(req, ack, 3));
  a3: assert property (bounded(req && data == 4'h3, 4))
      else $error("bounded failed");
  c1: cover property (req ##1 !req [*2:3] ##1 ack);
  a4: assert property (req [->1] ##1 ack [=2]);
  a5: assert property (s_eventually [1:5] ack);
  a6: assert property (req until_with ack);
  a7: assert property ((req ##1 ack) intersect (req ##[0:2] ack));
  a8: assume property (not (ack and req));
  a9: assert property (always [2:$] (req |-> ##1 ack));
  a10: assert property (if (req) ack else !ack);
  a11: assert property (req throughout (ack ##1 ack));
  a12: assert property (first_match(req ##[1:3] ack) |=> 1);
  a13: assert property (accept_on (rst) req |=> ack);
  a14: assert property (nexttime [2] ack);
  a15: assert property (req #-# ack);

  always @(posedge clk) begin
    p1: assert property (req |=> ack);
    assert final (data != 0);
  end
endmodule
