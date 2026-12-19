// The methods of a class use the members of the specialization of the
// parameterized base class that it extends (8.25): `pool` has the type
// `T [string]` of `pool_t #(string, T)`, not the type `T [int]` of the
// default specialization (as uvm_object_string_pool of UVM).
class item; endclass
class pool_t #(type KEY = int, type T = item);
  protected T pool[KEY];
  function int num(); return pool.num(); endfunction
endclass
class string_pool #(type T = item) extends pool_t #(string, T);
  function T get(string key);
    if (!pool.exists(key)) pool[key] = new;
    return pool[key];
  endfunction
endclass
module validate_class_spec;
  string_pool #(item) p = new;
  initial if (p.get("a") == null) $display("bad");
endmodule
