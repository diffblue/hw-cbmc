// Static variables of subroutines that svsynth does not synthesize, with
// an error each:
// - the result variable of 'cnt' keeps its value (13.4.1, 13.3.2) and is
//   written by calls in two procedures: it has two drivers, as a variable
//   of the module that two procedures write;
// - a call in a continuous assignment reads and writes the static
//   variable 'k', whose value from a previous call would be needed;
// - a delay in a static task: its calls could overlap in time and share
//   its static variables (13.3.1, 13.3.2).
module two_procs(input logic clk, output bit [3:0] x, y);
  function bit [3:0] cnt(); cnt++; endfunction
  always @(posedge clk) x <= cnt();
  always @(posedge clk) y <= cnt();
endmodule

module cont_assign(output bit [3:0] y);
  function bit [3:0] next(); static bit [3:0] k; k++; return k; endfunction
  assign y = next();
endmodule

module task_delay(input logic clk, output bit [3:0] y);
  task t(output bit [3:0] o); #1 o = 4'd1; endtask
  always @(posedge clk) t(y);
endmodule

module err_static(input logic clk);
  two_procs u1(.clk);
  cont_assign u2();
  task_delay u3(.clk);
endmodule
