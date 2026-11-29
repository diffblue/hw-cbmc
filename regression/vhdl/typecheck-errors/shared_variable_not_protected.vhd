-- IEEE 1076-2008 6.4.2.4: "If a given variable appears (directly or
-- indirectly) within a shared variable declaration, then the base type
-- of the subtype indication of the variable declaration shall be a
-- protected type." Legal in IEEE 1076-1993 (shared variables of any
-- type); illegal since 1076-2000.
entity shared_variable_not_protected is
end;
architecture rtl of shared_variable_not_protected is
  shared variable v : bit; -- illegal: not a protected type
begin
end;
