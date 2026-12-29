// Bind directives (A.1.4): the forms of the target and of the
// instantiation, in the compilation unit (A.1.2), a module, an interface
// and a generate block, with attribute instances.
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
  // a module_or_generate_item with attribute instances (A.1.4)
  (* keep, mark = 1 *) bind leaf chk c5 (a, b);
  generate
    bind leaf chk c6 (a, b);
  endgenerate
endmodule
bind bus tap t_unit [1:0] (.a(a));
// a description with attribute instances (A.1.2)
(* keep *) (* mark = 2 *) bind leaf chk c7 (a, b);
// the instantiation of the grammar ends with a semicolon of its own
bind leaf chk c8 (a, b);;
