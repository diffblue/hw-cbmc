// Packages, interfaces with tasks, enums, packed structures, strings,
// fork/join, events, disable, wait, case/casez, formatting, final.
package pk;
  typedef enum logic [1:0] {IDLE, RUN, DONE} st_t;
  localparam int DEPTH = 4;
  function automatic int twice(int x); return 2 * x; endfunction
endpackage

interface bus_if (input logic clk);
  logic [7:0] data;
  logic valid;
  modport src (output data, valid);
  task automatic send(input logic [7:0] d);
    data = d; valid = 1;
    @(posedge clk);
    valid = 0;
  endtask
endinterface

module consumer (bus_if b);
  always @(posedge b.clk) if (b.valid) $display("%0t: got %h", $time, b.data);
endmodule

module tb;
  import pk::*;
  logic clk = 0;
  always #5 clk = ~clk;
  bus_if bus (clk);
  consumer c (bus);
  st_t st;
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
  pair_t p;
  logic [7:0] mem [0:DEPTH-1];
  logic [3:0] a, b, y;
  string s;
  event ev;
  int n;
  always_comb y = a & b;
  initial begin
    st = IDLE;
    $display("st=%s next=%s num=%0d", st.name(), st.next().name(), st.num());
    p = '{hi: 4'ha, lo: 4'h5};
    $display("p=%h hi=%h lo=%h", p, p.hi, p.lo);
    p.lo = 4'hc;
    $display("p=%h", p);
    for (int i = 0; i < DEPTH; i++) mem[i] = twice(i) + 8'h10;
    $display("mem: %h %h %h %h", mem[0], mem[1], mem[2], mem[3]);
    a = 4'b1100; b = 4'b1010;
    #1 $display("y=%b", y);
    s = "hello";
    $display("%s has %0d chars, upper %s, sub %s", s, s.len(), s.toupper(), s.substr(1, 3));
    s = {s, " world"};
    $display("[%s] [%10s] [%-3d]", s, "x", 5);
    case (a)
      4'b1100: $display("case ok");
      default: $display("case bad");
    endcase
    casez (b)
      4'b1?1?: $display("casez ok");
      default: $display("casez bad");
    endcase
    fork
      begin #3 $display("%0t: fork a", $time); end
      begin #2 $display("%0t: fork b", $time); end
    join
    $display("%0t: joined", $time);
    fork
      #10 $display("%0t: any 1", $time);
      #4 $display("%0t: any 2", $time);
    join_any
    $display("%0t: join_any done", $time);
    fork
      begin @ev; $display("%0t: event seen", $time); end
    join_none
    #1 -> ev;
    begin : blk
      forever begin
        n++;
        if (n == 5) disable blk;
      end
    end
    $display("n=%0d", n);
    wait (n == 5) $display("wait ok");
    bus.send(8'hab);
    @(posedge clk);
    $display("signed: %0d %0d", -8'sd5 >>> 1, $signed(4'b1000));
    $display("%d|%5d|%0d|%b|%o|%x", 8'd7, 8'd7, -3, 4'b10x1, 9'o17, 12'hz0f);
    $display("real %f %g %e", 3.25, 1.5, 1234.5);
    $display("x: %b %d", 4'bx, 4'b1x00);
    $display("%0d %0d", 7 / 2, -7 % 3);
    $display("%0d", $clog2(17));
    $finish;
  end
  final $display("final block at %0t", $time);
endmodule
