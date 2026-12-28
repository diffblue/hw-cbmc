// Bind directives (23.11, A.1.4) with a target scope: the instances are
// added at the end of the target scope, in every instance of it.  The
// port connections and the parameter values are resolved in the target
// scope: `cnt`, `MAX`, `st` and `valid` are not visible where the
// directives are written.

module limit_chk #(parameter int LIMIT = 1, parameter type T = logic)
    (input logic clk, input logic [7:0] cnt, input T tag);
  a_limit: assert property (@(posedge clk) cnt <= LIMIT);
endmodule

module state_chk (input logic clk, input logic [1:0] st, output logic bad);
  assign bad = st == 2'b11;
  a_state: assert property (@(posedge clk) !bad);
endmodule

interface probe_if #(parameter int W = 1) (input logic [W-1:0] d);
  logic [W-1:0] last;
endinterface

program watch_p (input logic valid);
  initial if (valid) $display("valid");
endprogram

module counter #(parameter int MAX = 5) (input logic clk);
  typedef logic [3:0] tag_t;
  logic [7:0] cnt;
  logic [1:0] st;
  tag_t tag;
  wire bad;
  always @(posedge clk) cnt <= cnt == MAX ? 8'd0 : cnt + 8'd1;
  // a reference into an instance that a directive binds into this unit
  wire bad2 = s_chk.bad;
endmodule

interface bus_if (input logic clk);
  logic valid;
  logic [15:0] data;
endinterface

// a non-ANSI target
module old (clk, q);
  input clk;
  output [7:0] q;
  reg [7:0] q;
  always @(posedge clk) q <= q + 8'd1;
endmodule

module top (input logic clk);
  counter #(.MAX(9)) c1 (clk);
  counter c2 (clk);
  bus_if b (clk);
  wire [7:0] q;
  old o (clk, q);
  // directives in a module; `counter` and `bus_if` are target scopes
  bind counter state_chk s_chk (clk, st, bad);
  bind bus_if probe_if #(.W($bits(data))) p (.d(data));
  bind bus_if watch_p w (.*);
  // a reference into a bound instance of an instance
  wire [15:0] last = b.p.last;
endmodule

// directives of the compilation unit: named connections, a parameter
// value and a type of the target scope, `.name` and `.*` connections
bind counter limit_chk #(.LIMIT(MAX), .T(tag_t)) l_chk (.clk(clk), .cnt(cnt), .tag(tag));
bind old limit_chk #(255) l_chk (.clk, .cnt(q), .tag(clk));
// two instances in one directive
bind bus_if probe_if p1 (.d(valid)), p2 (.d(clk));
