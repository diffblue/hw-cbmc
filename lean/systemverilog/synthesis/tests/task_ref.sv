// The formal of a 'ref' argument is an alias of the actual (13.5.2):
// writes through it are writes of the actual, also of an element of an
// unpacked array with a constant index and of a member of an unpacked
// structure, and the subroutine sees the writes of the actual (bump reads
// y after writing r); `const ref` reads the actual.
module task_ref(input logic clk, input logic [7:0] a, output logic [7:0] y, z, w, x, q);
  typedef struct { logic [7:0] f; logic [7:0] g; } s_t;
  s_t s;
  logic [7:0] mem [0:1];
  task automatic swap(ref logic [7:0] p, ref logic [7:0] r);
    logic [7:0] t;
    t = p; p = r; r = t;
  endtask
  function automatic logic [7:0] addto(ref logic [7:0] acc, input logic [7:0] v,
                                       const ref logic [7:0] k);
    acc = acc + v + k;
    return acc;
  endfunction
  task automatic bump(ref logic [7:0] r);
    r = r + 8'd1;
    w = r + y;
  endtask
  task automatic set200(ref logic [7:0] r);
    r = 8'd200;
  endtask
  always_comb begin
    s.f = a; s.g = 8'd3;
    swap(s.f, s.g);
    y = s.f;
    z = s.g;
    z = addto(z, 8'd1, y);
    bump(y);
  end
  // in an initial procedure: the initial value of a register
  initial begin
    mem[0] = 8'd123;
    set200(mem[0]);
  end
  always_ff @(posedge clk) mem[0] <= a;
  assign x = mem[0];
  always_ff @(posedge clk) begin
    q = a;
    swap(q, mem[1]);
  end
endmodule
