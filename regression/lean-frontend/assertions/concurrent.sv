// Concurrent assertions carried over by the Lean front end
module main(input clk, input rst, input req);
  reg [3:0] x;
  reg busy, ack;
  initial begin x = 0; busy = 0; ack = 0; end
  always @(posedge clk) begin
    if (rst) x <= 0; else x <= x + 1;
    busy <= req;
    ack <= busy;
  end
  p0: assert property (@(posedge clk) x != 5);
  p1: assert property (@(posedge clk) disable iff (rst) x == 1 |=> x == 2);
  p2: assert property (@(posedge clk) req |-> ##2 ack);
  p3: assert property (@(posedge clk) req ##1 busy |-> ##[0:1] ack);
  p4: assert property (@(posedge clk) $rose(busy) |-> $past(req));
  p5: assert property (@(posedge clk) $fell(x[0]) |-> $stable(x[3]) || x[1:0] == 2'b10);
  p6: assert property (@(posedge clk) rst |=> x == 0);
  p7: assert property (@(posedge clk) s_eventually x == 3);
  p8: assume property (@(posedge clk) !rst);
  assert property (@(posedge clk) always x != 15);
endmodule
