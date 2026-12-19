// Nets of a nettype with a resolution function are not simulated (6.6.7)
module top;
  function automatic real real_sum(input real driver[]);
    real_sum = 0.0;
    foreach (driver[i]) real_sum += driver[i];
  endfunction
  nettype real real_net with real_sum;
  real_net n;
  assign n = 1.0;
  assign n = 2.0;
  initial #1 $display("%f", n);
endmodule
