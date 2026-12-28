// Bind directives (A.1.4): the forms of the target and of the
// instantiation, in the compilation unit, a module, an interface, a
// program and a generate block.
module chk #(parameter int P = 0, parameter type T = logic) (input logic a, input logic b);
endmodule
interface tap (input logic a);
endinterface
module leaf;
  logic a, b;
endmodule
interface bus;
  logic a;
  bind leaf tap t_bus (.a);
endinterface
program prog;
  bind leaf tap t_prog (a);
endprogram
module top;
  leaf u1 (), u2 ();
  leaf arr [1:0] ();
  bus i ();
  prog p ();
  // bind_target_scope
  bind leaf chk c0 (a, b);
  // bind_target_scope : bind_target_instance_list
  bind leaf : u1, top.u2, arr[0] chk #(1, int) c1 (.a(a), .b(b));
  // bind_target_instance, with a constant bit-select
  bind arr[1] chk #(.P(2), .T(byte)) c2 (.a, .b);
  bind $root.top.u1 chk c3 (.*), c4 (.a(a), .*);
  if (1) begin : g
    (* keep *) bind top.i tap t_gen (.a(a));
  end
endmodule
bind bus tap t_unit [1:0] (.a(a));
