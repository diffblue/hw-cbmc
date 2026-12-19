// Concurrent assertions that hold (16.14): a request/acknowledge protocol
// checked with |->, ##[m:n], $rose, $past, $stable, [*n], disable iff.
module tb;
  logic clk = 0, rst = 1;
  logic req = 0, ack = 0;
  logic [3:0] cnt = 0;
  always #5 clk = ~clk;

  // requests are acknowledged one to three cycles later
  a_ack: assert property (@(posedge clk) disable iff (rst) $rose(req) |-> ##[1:3] ack);
  // the counter increments every cycle after the reset
  a_cnt: assert property (@(posedge clk) disable iff (rst) !$past(rst) |-> cnt == $past(cnt) + 4'd1);
  // a request is held until the acknowledgement
  a_hold: assert property (@(posedge clk) req && !ack |=> req);
  // an acknowledgement lasts two cycles
  a_two: assert property (@(posedge clk) $rose(ack) |-> ack [*2]);
  a_stable: assert property (@(posedge clk) ack ##1 ack |-> $stable(req) or !req);

  always @(posedge clk) if (rst) cnt <= 0; else cnt <= cnt + 1;

  initial begin
    repeat (2) @(negedge clk);
    rst = 0;
    @(negedge clk) req = 1;
    repeat (2) @(negedge clk);
    ack = 1;
    repeat (2) @(negedge clk);
    req = 0; ack = 0;
    @(negedge clk) req = 1;
    @(negedge clk) ack = 1;
    repeat (2) @(negedge clk);
    req = 0; ack = 0;
    repeat (3) @(negedge clk);
    $display("done at %0t", $time);
    $finish;
  end
endmodule
