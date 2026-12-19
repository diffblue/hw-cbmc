// At $finish, the pending attempts of strong properties fail, those of
// weak ones do not (16.12.15); an attempt cancelled by `disable iff`
// before is not pending.
module m;
  logic clk = 0, req = 0, ack = 0, rst = 0;
  always #5 clk = !clk;
  p1: assert property (@(posedge clk) req |-> s_eventually ack)
        else $display("p1 failed at %0t", $time);
  p2: assert property (@(posedge clk) req |-> ##[1:$] ack);
  p3: assert property (@(posedge clk) disable iff (rst) req |-> strong(##[1:$] ack));
  p4: assert property (@(posedge clk) req |-> strong(##[1:$] ack));
  initial begin
    // the first request is acknowledged, the second one is not
    #12 req = 1; #10 req = 0;
    #10 ack = 1; #10 ack = 0;
    #10 req = 1; #10 req = 0;
    #8 rst = 1; #1 rst = 0;
    #21 $finish;
  end
  final $display("final at %0t", $time);
endmodule
