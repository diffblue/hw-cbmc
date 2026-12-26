module main(input clk);
  // 1800-2017 6.12.1: realtime is a synonym of real
  realtime r;
  realtime d = 0.5;
  real c = 0.25;
  initial r = 1.5;
  always @(posedge clk) r <= 2.5;
  always @(posedge clk) c = d;

  function automatic realtime f(realtime x);
    return x;
  endfunction

  p0: assert property (@(posedge clk) r == 1.5 || r == 2.5);
  p1: assert property (@(posedge clk) 1 |=> r == 2.5);
  p2: assert property (@(posedge clk) d == 0.5);
  p3: assert property (@(posedge clk) 1 |=> c == 0.5);
  p4: assert property (@(posedge clk) f(1.5) == 1.5);
  p5: assert property (@(posedge clk) r == 1.5);
endmodule
