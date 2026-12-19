// Concurrent assertions that fail (16.14): the failure is reported at the
// clock tick where the attempt is decided, with sampled values (16.5.1).
module tb;
  logic clk = 0;
  logic req = 0, ack = 0;
  always #5 clk = ~clk;

  a_resp: assert property (@(posedge clk) req |-> ##[1:2] ack);
  assert property (@(posedge clk) ack |=> !ack)
    else $display("t=%0t: ack held for more than one cycle", $time);
  a_seq: assert property (@(posedge clk) $fell(req) |-> !req [*3]);

  initial begin
    // Sampled values at the ticks 5, 15, ..., 125:
    //   req: 1 at 5, 75 and 95, otherwise 0
    //   ack: 1 at 45, 55 and 105, otherwise 0
    // a_resp: the attempts at 5 and 75 fail at 25 and 95; the one at 95 passes
    // ack |=> !ack: the attempt at 45 fails at 55
    // a_seq: req falls at 15, 85 and 105; the attempt at 85 fails at 95
    req = 1;
    #10 req = 0;
    #30 ack = 1;
    #20 ack = 0;
    #10 req = 1;
    #10 req = 0;
    #10 req = 1;
    #10 ack = 1; req = 0;
    #10 ack = 0;
    #20 $finish;
  end
endmodule
